// ============================================================
// DISTRIBUTED UNIVERSAL TURING MACHINE — REACT ARTIFACT
// TOC Bridge: Unit 5 (TM) ↔ Unit 6 (Decidability) + Byzantine BFT
// Author: Senior Creative Dev / CS Researcher
// Aesthetic: Dark Neon Fintech / Cyberpunk 2026
// ============================================================

import { useState, useEffect, useRef, useCallback, useMemo } from "react";

// ─────────────────────────────────────────────────────────────
// SECTION 1: LOGIC LAYER — TuringMachine + ConsensusManager
// ─────────────────────────────────────────────────────────────

/**
 * Formal 5-tuple Turing Machine: (Σ, Γ, s, δ, H)
 * Σ = input alphabet, Γ = tape alphabet (⊇ Σ ∪ {□}),
 * s = start state, δ = transition function, H = halting states
 */
class TuringMachine {
  constructor(id, transitions, startState, haltStates, isMalicious = false) {
    this.id = id;
    this.transitions = transitions; // δ: Q × Γ → Q × Γ × {L, R}
    this.startState = startState;   // s ∈ Q
    this.haltStates = haltStates;   // H ⊆ Q
    this.isMalicious = isMalicious; // Byzantine node flag

    this.tape = [];
    this.head = 0;
    this.currentState = startState;
    this.halted = false;
    this.accepted = false;
    this.steps = 0;
    this.log = [];
  }

  reset(input) {
    // Initialize tape: spread input chars, pad with blanks
    this.tape = input.length > 0 ? [...input] : ["□"];
    this.head = 0;
    this.currentState = this.startState;
    this.halted = false;
    this.accepted = false;
    this.steps = 0;
    this.log = [`[INIT] State: ${this.startState} | Tape: ${this.tape.join("")}`];
  }

  readSymbol() {
    return this.tape[this.head] ?? "□"; // □ = blank (Γ \ Σ)
  }

  writeSymbol(sym) {
    this.tape[this.head] = sym;
  }

  moveHead(dir) {
    if (dir === "R") {
      this.head++;
      if (this.head >= this.tape.length) this.tape.push("□");
    } else if (dir === "L") {
      if (this.head > 0) this.head--;
      else { this.tape.unshift("□"); /* extend left */ }
    }
  }

  /**
   * δ(q, a) → (q', b, d) — one step of computation
   * If node is malicious (Byzantine), randomly corrupt the transition.
   */
  step() {
    if (this.halted) return null;

    const sym = this.readSymbol();
    const key = `${this.currentState},${sym}`;

    let transition = this.transitions[key];

    // ── Byzantine Fault: randomize transition to simulate malicious node ──
    if (this.isMalicious && transition && Math.random() < 0.6) {
      const allKeys = Object.keys(this.transitions);
      const rKey = allKeys[Math.floor(Math.random() * allKeys.length)];
      const rTrans = this.transitions[rKey];
      // Corrupt: random write symbol, random direction
      transition = {
        nextState: rTrans.nextState,
        write: ["0", "1", "a", "b", "c", "X", "Y", "□"][Math.floor(Math.random() * 8)],
        move: Math.random() < 0.5 ? "L" : "R",
      };
      this.log.push(`[BYZANTINE] Corrupted δ(${this.currentState},${sym}) → faked`);
    }

    if (!transition) {
      // No transition found → implicit rejection (undecidable path)
      this.halted = true;
      this.accepted = false;
      this.log.push(`[REJECT] No δ for (${this.currentState}, ${sym})`);
      return null;
    }

    const { nextState, write, move } = transition;
    this.writeSymbol(write);
    this.log.push(`δ(${this.currentState}, ${sym}) → (${nextState}, ${write}, ${move})`);
    this.currentState = nextState;
    this.moveHead(move);
    this.steps++;

    if (this.haltStates.has(nextState)) {
      this.halted = true;
      this.accepted = nextState === "qAccept";
      this.log.push(`[HALT] ${this.accepted ? "ACCEPT ✓" : "REJECT ✗"} after ${this.steps} steps`);
    }

    return { state: nextState, write, move, tape: [...this.tape], head: this.head };
  }

  getSnapshot() {
    return {
      id: this.id,
      tape: [...this.tape],
      head: this.head,
      state: this.currentState,
      halted: this.halted,
      accepted: this.accepted,
      isMalicious: this.isMalicious,
      log: [...this.log].slice(-5),
    };
  }
}

// ─────────────────────────────────────────────────────────────
// TRANSITION TABLE: aⁿbⁿcⁿ recognizer (Unit 5 classic)
// Language: {aⁿbⁿcⁿ | n ≥ 1} — NOT context-free (pumping lemma)
// This proves the Chomsky hierarchy: CFL ⊂ CSL ⊆ REC
// ─────────────────────────────────────────────────────────────
const AN_BN_CN = {
  // Phase 1: Mark one 'a' as X
  "q0,a": { nextState: "q1", write: "X", move: "R" },
  "q0,X": { nextState: "q0", write: "X", move: "R" },
  "q0,Y": { nextState: "q3", write: "Y", move: "R" }, // all a's marked
  // Phase 2: Scan right past a's and Y's to find b
  "q1,a": { nextState: "q1", write: "a", move: "R" },
  "q1,Y": { nextState: "q1", write: "Y", move: "R" },
  "q1,b": { nextState: "q2", write: "Y", move: "R" }, // mark one b
  // Phase 3: Scan right past b's and Z's to find c
  "q2,b": { nextState: "q2", write: "b", move: "R" },
  "q2,Z": { nextState: "q2", write: "Z", move: "R" },
  "q2,c": { nextState: "q5", write: "Z", move: "L" }, // mark one c
  // Phase 4: Return to leftmost X
  "q5,Z": { nextState: "q5", write: "Z", move: "L" },
  "q5,b": { nextState: "q5", write: "b", move: "L" },
  "q5,Y": { nextState: "q5", write: "Y", move: "L" },
  "q5,a": { nextState: "q5", write: "a", move: "L" },
  "q5,X": { nextState: "q0", write: "X", move: "R" }, // restart loop
  // Phase 5: Verify all b's and c's consumed
  "q3,Y": { nextState: "q3", write: "Y", move: "R" },
  "q3,Z": { nextState: "q4", write: "Z", move: "R" },
  "q4,Z": { nextState: "q4", write: "Z", move: "R" },
  "q4,□": { nextState: "qAccept", write: "□", move: "R" },
};

// ─────────────────────────────────────────────────────────────
// TRANSITION TABLE: Palindrome Checker over {a,b}
// ─────────────────────────────────────────────────────────────
const PALINDROME = {
  // Read left char, mark it, scan to right end, match
  "q0,a": { nextState: "qa1", write: "X", move: "R" },
  "q0,b": { nextState: "qb1", write: "X", move: "R" },
  "q0,X": { nextState: "qAccept", write: "X", move: "R" },
  "q0,□": { nextState: "qAccept", write: "□", move: "R" },
  // Scanning right for 'a'
  "qa1,a": { nextState: "qa1", write: "a", move: "R" },
  "qa1,b": { nextState: "qa1", write: "b", move: "R" },
  "qa1,X": { nextState: "qa1", write: "X", move: "R" },
  "qa1,□": { nextState: "qa2", write: "□", move: "L" },
  // Match rightmost with 'a'
  "qa2,a": { nextState: "q0", write: "X", move: "L" },
  "qa2,b": { nextState: "qReject", write: "b", move: "R" },
  "qa2,X": { nextState: "qAccept", write: "X", move: "R" },
  // Scanning right for 'b'
  "qb1,a": { nextState: "qb1", write: "a", move: "R" },
  "qb1,b": { nextState: "qb1", write: "b", move: "R" },
  "qb1,X": { nextState: "qb1", write: "X", move: "R" },
  "qb1,□": { nextState: "qb2", write: "□", move: "L" },
  // Match rightmost with 'b'
  "qb2,b": { nextState: "q0", write: "X", move: "L" },
  "qb2,a": { nextState: "qReject", write: "a", move: "R" },
  "qb2,X": { nextState: "qAccept", write: "X", move: "R" },
  // Return to left
  "q0,a,return": { nextState: "q0", write: "a", move: "L" },
};

// ─────────────────────────────────────────────────────────────
// TRANSITION TABLE: Binary Increment (add 1 to binary number)
// ─────────────────────────────────────────────────────────────
const BINARY_INCREMENT = {
  "q0,0": { nextState: "q0", write: "0", move: "R" },
  "q0,1": { nextState: "q0", write: "1", move: "R" },
  "q0,□": { nextState: "q1", write: "□", move: "L" },
  "q1,1": { nextState: "q1", write: "0", move: "L" }, // carry propagation
  "q1,0": { nextState: "qAccept", write: "1", move: "R" }, // stop carry
  "q1,□": { nextState: "qAccept", write: "1", move: "R" }, // overflow: 111→1000
};

// ─────────────────────────────────────────────────────────────
// TRANSITION TABLE: Infinite Loop (Halting Problem Demo)
// This machine NEVER halts — illustrates undecidability
// No algorithm can determine if THIS machine halts (Rice's Theorem)
// ─────────────────────────────────────────────────────────────
const INFINITE_LOOP = {
  "qLoop,0": { nextState: "qLoop", write: "1", move: "R" },
  "qLoop,1": { nextState: "qLoop", write: "0", move: "L" },
  "qLoop,□": { nextState: "qLoop", write: "0", move: "R" },
};

const PRESETS = {
  anbnc: {
    label: "aⁿbⁿcⁿ",
    icon: "∀",
    transitions: AN_BN_CN,
    start: "q0",
    halts: new Set(["qAccept", "qReject"]),
    defaultInput: "aaabbbccc",
    description: "Proves CFL ⊂ CSL. Not context-free by pumping lemma.",
    color: "#00ff88",
  },
  palindrome: {
    label: "Palindrome",
    icon: "↔",
    transitions: PALINDROME,
    start: "q0",
    halts: new Set(["qAccept", "qReject"]),
    defaultInput: "abacaba",
    description: "Recognizes {w | w = wᴿ} over {a,b}*.",
    color: "#00ccff",
  },
  binary: {
    label: "Binary +1",
    icon: "+",
    transitions: BINARY_INCREMENT,
    start: "q0",
    halts: new Set(["qAccept"]),
    defaultInput: "1011",
    description: "Increments binary integer. Carry propagation via δ.",
    color: "#ff6b00",
  },
  infinite: {
    label: "∞ Loop",
    icon: "∞",
    transitions: INFINITE_LOOP,
    start: "qLoop",
    halts: new Set([]),
    defaultInput: "010",
    description: "Never halts — illustrates the Halting Problem (undecidable).",
    color: "#ff0055",
  },
};

/**
 * ConsensusManager — Byzantine Fault Tolerant majority voting
 * Uses 5 nodes (n=5), tolerates f=1 malicious node (n ≥ 3f+1 = 4)
 * Consensus: majority vote on tape state after each step
 */
class ConsensusManager {
  constructor(preset) {
    const { transitions, start, halts } = preset;
    // Node 2 (index=2) is the Byzantine/malicious node
    this.nodes = Array.from({ length: 5 }, (_, i) =>
      new TuringMachine(i, transitions, start, halts, i === 2)
    );
    this.consensusTape = [];
    this.consensusLog = [];
    this.round = 0;
  }

  init(input) {
    this.nodes.forEach((n) => n.reset(input));
    this.consensusTape = [...(this.nodes[0].tape)];
    this.round = 0;
    this.consensusLog = ["[CONSENSUS] Network initialized. BFT-5 ready."];
  }

  /**
   * One consensus round:
   * 1. Each node takes a step
   * 2. Collect tape proposals from honest nodes
   * 3. Majority vote determines canonical tape (BFT)
   */
  step() {
    this.round++;
    const snapshots = this.nodes.map((n) => {
      n.step();
      return n.getSnapshot();
    });

    // BFT Majority Vote: compare tape string proposals
    const proposals = snapshots.map((s) => s.tape.join(""));
    const freq = {};
    proposals.forEach((p) => { freq[p] = (freq[p] || 0) + 1; });

    // Find majority (≥ 3 out of 5 nodes agree)
    let consensus = null, maxVotes = 0;
    for (const [tape, votes] of Object.entries(freq)) {
      if (votes > maxVotes) { maxVotes = votes; consensus = tape; }
    }

    const reached = maxVotes >= 3;
    this.consensusTape = consensus ? consensus.split("") : this.consensusTape;

    const malSnap = snapshots[2];
    const isByzantine = malSnap.log.some((l) => l.includes("BYZANTINE"));

    this.consensusLog.push(
      `[R${this.round}] Votes: ${JSON.stringify(freq)} | BFT: ${reached ? "✓ CONSENSUS" : "⚠ SPLIT"}`
    );

    return { snapshots, consensus, reached, isByzantine, freq, round: this.round };
  }

  getSnapshots() {
    return this.nodes.map((n) => n.getSnapshot());
  }
}

// ─────────────────────────────────────────────────────────────
// SECTION 2: 3D SCENE — Crystal Nodes + DNA Helix Tape
// Built with pure CSS 3D transforms (no R3F dependency needed in artifact)
// ─────────────────────────────────────────────────────────────

function CrystalNode({ index, snapshot, pulsing, total = 5 }) {
  const angle = (index / total) * 2 * Math.PI - Math.PI / 2;
  const radius = 140;
  const cx = 50 + (radius * Math.cos(angle)) / 3.5;
  const cy = 50 + (radius * Math.sin(angle)) / 3.5;

  const isMalicious = snapshot?.isMalicious;
  const isHalted = snapshot?.halted;
  const accepted = snapshot?.accepted;

  let color = "#00ff88";
  if (isMalicious) color = "#ff0055";
  else if (isHalted && accepted) color = "#00ffcc";
  else if (isHalted && !accepted) color = "#ff6600";

  const size = pulsing ? 28 : 22;

  return (
    <div
      style={{
        position: "absolute",
        left: `${cx}%`,
        top: `${cy}%`,
        transform: "translate(-50%, -50%)",
        transition: "all 0.3s ease",
      }}
    >
      {/* Crystal body — CSS polygon */}
      <div
        style={{
          width: size,
          height: size,
          background: isMalicious
            ? `radial-gradient(circle, #ff004488, #ff0055aa)`
            : `radial-gradient(circle, ${color}44, ${color}99)`,
          border: `1.5px solid ${color}`,
          borderRadius: "3px",
          transform: `rotate(45deg) ${pulsing ? "scale(1.3)" : "scale(1)"}`,
          boxShadow: `0 0 ${pulsing ? 24 : 12}px ${color}, 0 0 ${pulsing ? 48 : 24}px ${color}44`,
          transition: "all 0.25s ease",
          animation: pulsing ? "none" : `crystalFloat ${2 + index * 0.4}s ease-in-out infinite alternate`,
        }}
      />
      {/* Node label */}
      <div
        style={{
          position: "absolute",
          top: "100%",
          left: "50%",
          transform: "translateX(-50%)",
          marginTop: 6,
          fontSize: 9,
          fontFamily: "'JetBrains Mono', monospace",
          color: isMalicious ? "#ff0055" : color,
          whiteSpace: "nowrap",
          textShadow: `0 0 6px ${color}`,
          letterSpacing: "0.05em",
        }}
      >
        {isMalicious ? "⚠ BYZANTINE" : `NODE-${index}`}
      </div>
      {/* State bubble */}
      {snapshot && (
        <div
          style={{
            position: "absolute",
            bottom: "100%",
            left: "50%",
            transform: "translateX(-50%)",
            marginBottom: 4,
            fontSize: 8,
            fontFamily: "'JetBrains Mono', monospace",
            color: "#ffffff99",
            whiteSpace: "nowrap",
            background: "#00000066",
            padding: "1px 4px",
            borderRadius: 3,
            border: `1px solid ${color}33`,
          }}
        >
          {snapshot.state}
        </div>
      )}
    </div>
  );
}

function HelixTape({ tape, head }) {
  const visible = 16;
  const start = Math.max(0, head - Math.floor(visible / 2));
  const cells = Array.from({ length: visible }, (_, i) => {
    const idx = start + i;
    return { idx, sym: tape[idx] ?? "□", isHead: idx === head };
  });

  return (
    <div style={{ display: "flex", alignItems: "center", justifyContent: "center", gap: 2 }}>
      {cells.map(({ idx, sym, isHead }, i) => {
        const wave = Math.sin((i / visible) * Math.PI);
        const translateY = Math.sin((i / visible) * Math.PI * 2) * 10;
        return (
          <div key={idx} style={{ display: "flex", flexDirection: "column", alignItems: "center" }}>
            {/* Upper strand dot */}
            <div style={{
              width: 4, height: 4, borderRadius: "50%",
              background: isHead ? "#00ff88" : "#00ff8844",
              boxShadow: isHead ? "0 0 8px #00ff88" : "none",
              marginBottom: 2,
              transform: `translateY(${-translateY}px)`,
              transition: "all 0.2s",
            }} />
            {/* Cell */}
            <div style={{
              width: isHead ? 28 : 22,
              height: isHead ? 28 : 22,
              display: "flex",
              alignItems: "center",
              justifyContent: "center",
              border: isHead ? "1.5px solid #00ff88" : "1px solid #ffffff22",
              borderRadius: 4,
              background: isHead ? "#00ff8822" : "#ffffff08",
              fontSize: isHead ? 13 : 10,
              fontFamily: "'JetBrains Mono', monospace",
              color: isHead ? "#00ff88" : "#ffffff77",
              boxShadow: isHead ? "0 0 14px #00ff88aa" : "none",
              transition: "all 0.2s ease",
              transform: `translateY(${translateY * 0.3}px)`,
              position: "relative",
            }}>
              {sym}
              {isHead && (
                <div style={{
                  position: "absolute", top: -14,
                  fontSize: 8, color: "#00ff88",
                  fontFamily: "monospace",
                }}>▼</div>
              )}
            </div>
            {/* Lower strand dot */}
            <div style={{
              width: 4, height: 4, borderRadius: "50%",
              background: isHead ? "#00ccff" : "#00ccff33",
              marginTop: 2,
              transform: `translateY(${translateY}px)`,
              transition: "all 0.2s",
            }} />
          </div>
        );
      })}
    </div>
  );
}

function NetworkScene({ snapshots, pulsing }) {
  return (
    <div style={{
      position: "relative",
      width: "100%",
      height: "100%",
      display: "flex",
      alignItems: "center",
      justifyContent: "center",
    }}>
      {/* Circular connection lines */}
      <svg style={{ position: "absolute", width: "100%", height: "100%", opacity: 0.25 }}>
        {snapshots.map((_, i) => {
          const total = 5;
          const a1 = (i / total) * 2 * Math.PI - Math.PI / 2;
          const a2 = ((i + 1) / total) * 2 * Math.PI - Math.PI / 2;
          const r = 40;
          const x1 = 50 + r * Math.cos(a1);
          const y1 = 50 + r * Math.sin(a1);
          const x2 = 50 + r * Math.cos(a2);
          const y2 = 50 + r * Math.sin(a2);
          return (
            <line
              key={i}
              x1={`${x1}%`} y1={`${y1}%`}
              x2={`${x2}%`} y2={`${y2}%`}
              stroke={pulsing ? "#00ff88" : "#00ff8855"}
              strokeWidth={pulsing ? 1.5 : 0.5}
            />
          );
        })}
        {/* Center hub lines */}
        {snapshots.map((_, i) => {
          const total = 5;
          const a = (i / total) * 2 * Math.PI - Math.PI / 2;
          const r = 40;
          const x = 50 + r * Math.cos(a);
          const y = 50 + r * Math.sin(a);
          return (
            <line key={`hub-${i}`}
              x1="50%" y1="50%"
              x2={`${x}%`} y2={`${y}%`}
              stroke="#ffffff15"
              strokeWidth="0.5"
              strokeDasharray="4 4"
            />
          );
        })}
      </svg>

      {/* Crystal nodes */}
      {snapshots.map((snap, i) => (
        <CrystalNode key={i} index={i} snapshot={snap} pulsing={pulsing} />
      ))}

      {/* Center consensus indicator */}
      <div style={{
        position: "absolute",
        left: "50%", top: "50%",
        transform: "translate(-50%, -50%)",
        textAlign: "center",
      }}>
        <div style={{
          width: 48, height: 48,
          border: `2px solid ${pulsing ? "#00ff88" : "#00ff8844"}`,
          borderRadius: "50%",
          display: "flex", alignItems: "center", justifyContent: "center",
          background: pulsing ? "#00ff8822" : "#00000044",
          boxShadow: pulsing ? "0 0 32px #00ff8866, 0 0 64px #00ff8833" : "none",
          transition: "all 0.3s",
          fontSize: 11,
          color: "#00ff88",
          fontFamily: "monospace",
        }}>
          BFT
        </div>
      </div>
    </div>
  );
}

// ─────────────────────────────────────────────────────────────
// SECTION 3: HUD COMPONENTS
// ─────────────────────────────────────────────────────────────

function GlassPanel({ children, style = {} }) {
  return (
    <div style={{
      background: "rgba(18, 18, 18, 0.82)",
      border: "1px solid rgba(0, 255, 136, 0.18)",
      borderRadius: 10,
      backdropFilter: "blur(16px)",
      boxShadow: "0 8px 32px rgba(0,0,0,0.6), inset 0 1px 0 rgba(255,255,255,0.05)",
      ...style,
    }}>
      {children}
    </div>
  );
}

function TransitionLog({ logs }) {
  const ref = useRef(null);
  useEffect(() => {
    if (ref.current) ref.current.scrollTop = ref.current.scrollHeight;
  }, [logs]);

  return (
    <div ref={ref} style={{
      height: 120,
      overflowY: "auto",
      fontFamily: "'JetBrains Mono', monospace",
      fontSize: 9,
      color: "#00ff8899",
      padding: "6px 0",
      scrollbarWidth: "thin",
      scrollbarColor: "#00ff8833 transparent",
    }}>
      {logs.length === 0 && (
        <div style={{ color: "#ffffff33", paddingTop: 4 }}>Awaiting computation...</div>
      )}
      {logs.map((l, i) => (
        <div key={i} style={{
          padding: "1px 0",
          color: l.includes("BYZANTINE") ? "#ff005599"
            : l.includes("ACCEPT") ? "#00ff88cc"
            : l.includes("REJECT") ? "#ff660099"
            : l.includes("CONSENSUS") ? "#00ccffcc"
            : "#00ff8866",
          borderLeft: l.includes("CONSENSUS") ? "2px solid #00ccff44" : "none",
          paddingLeft: l.includes("CONSENSUS") ? 6 : 0,
        }}>
          {l}
        </div>
      ))}
    </div>
  );
}

function StatusBadge({ label, value, accent = "#00ff88" }) {
  return (
    <div style={{ display: "flex", flexDirection: "column", gap: 2 }}>
      <div style={{ fontSize: 8, color: "#ffffff44", fontFamily: "monospace", letterSpacing: "0.1em", textTransform: "uppercase" }}>
        {label}
      </div>
      <div style={{
        fontSize: 13,
        fontFamily: "'JetBrains Mono', monospace",
        color: accent,
        textShadow: `0 0 8px ${accent}88`,
        letterSpacing: "0.05em",
      }}>
        {value || "—"}
      </div>
    </div>
  );
}

function PresetButton({ preset, id, active, onClick }) {
  return (
    <button
      onClick={() => onClick(id)}
      style={{
        background: active ? `${preset.color}22` : "rgba(255,255,255,0.03)",
        border: `1px solid ${active ? preset.color : "rgba(255,255,255,0.1)"}`,
        borderRadius: 6,
        color: active ? preset.color : "#ffffff88",
        fontFamily: "'JetBrains Mono', monospace",
        fontSize: 10,
        padding: "6px 10px",
        cursor: "pointer",
        transition: "all 0.2s",
        textAlign: "left",
        boxShadow: active ? `0 0 12px ${preset.color}44` : "none",
        display: "flex",
        flexDirection: "column",
        gap: 2,
      }}
    >
      <span style={{ fontSize: 13 }}>{preset.icon} {preset.label}</span>
      <span style={{ fontSize: 8, color: active ? `${preset.color}99` : "#ffffff33", lineHeight: 1.3 }}>
        {preset.description}
      </span>
    </button>
  );
}

// ─────────────────────────────────────────────────────────────
// SECTION 4: MAIN APP
// ─────────────────────────────────────────────────────────────

const CSS = `
  @import url('https://fonts.googleapis.com/css2?family=JetBrains+Mono:wght@300;400;500;600&family=Orbitron:wght@400;700;900&display=swap');

  * { box-sizing: border-box; margin: 0; padding: 0; }
  body { background: #0a0a0a; }

  @keyframes crystalFloat {
    from { transform: rotate(45deg) translateY(0px); }
    to   { transform: rotate(45deg) translateY(-6px); }
  }

  @keyframes scanline {
    from { transform: translateY(-100%); }
    to   { transform: translateY(100vh); }
  }

  @keyframes pulse {
    0%,100% { opacity: 1; }
    50% { opacity: 0.4; }
  }

  @keyframes gridScroll {
    from { background-position: 0 0; }
    to { background-position: 0 40px; }
  }

  ::-webkit-scrollbar { width: 4px; }
  ::-webkit-scrollbar-track { background: transparent; }
  ::-webkit-scrollbar-thumb { background: #00ff8833; border-radius: 2px; }

  button:hover { filter: brightness(1.2); transform: translateY(-1px); }
  button:active { transform: translateY(0); }
`;

export default function App() {
  const [presetId, setPresetId] = useState("anbnc");
  const [input, setInput] = useState("aaabbbccc");
  const [running, setRunning] = useState(false);
  const [speed, setSpeed] = useState(400);
  const [snapshots, setSnapshots] = useState([]);
  const [consensusLog, setConsensusLog] = useState([]);
  const [consensusTape, setConsensusTape] = useState([]);
  const [consensusHead, setConsensusHead] = useState(0);
  const [currentState, setCurrentState] = useState("—");
  const [pulsing, setPulsing] = useState(false);
  const [round, setRound] = useState(0);
  const [halted, setHalted] = useState(false);
  const [accepted, setAccepted] = useState(null);
  const [stepCount, setStepCount] = useState(0);

  const managerRef = useRef(null);
  const intervalRef = useRef(null);
  const pulseTimeoutRef = useRef(null);

  const preset = PRESETS[presetId];

  // Initialize manager on preset change
  useEffect(() => {
    managerRef.current = new ConsensusManager(preset);
    managerRef.current.init(input);
    const snaps = managerRef.current.getSnapshots();
    setSnapshots(snaps);
    setConsensusTape(snaps[0]?.tape ?? []);
    setConsensusHead(0);
    setCurrentState(preset.start);
    setConsensusLog([`[SYSTEM] Loaded: ${preset.label}`]);
    setRound(0);
    setHalted(false);
    setAccepted(null);
    setRunning(false);
    setStepCount(0);
    setPulsing(false);
    if (intervalRef.current) clearInterval(intervalRef.current);
  }, [presetId]);

  const triggerPulse = useCallback(() => {
    setPulsing(true);
    if (pulseTimeoutRef.current) clearTimeout(pulseTimeoutRef.current);
    pulseTimeoutRef.current = setTimeout(() => setPulsing(false), 600);
  }, []);

  const doStep = useCallback(() => {
    const mgr = managerRef.current;
    if (!mgr) return;

    // Safety: prevent infinite loop from blocking UI (max 2000 steps for demo)
    if (stepCount > 2000) {
      setHalted(true);
      setRunning(false);
      setConsensusLog((l) => [...l, "[HALT] Step limit reached. Likely non-halting TM (Halting Problem)."]);
      clearInterval(intervalRef.current);
      return;
    }

    const result = mgr.step();
    const snaps = mgr.getSnapshots();

    setSnapshots([...snaps]);
    setConsensusLog((prev) => [...prev, ...mgr.consensusLog.slice(-2)]);
    mgr.consensusLog = [];

    if (result.reached) triggerPulse();

    setConsensusTape(result.consensus?.split("") ?? []);
    setRound(result.round);
    setStepCount((s) => s + 1);

    const honestSnap = snaps.find((s) => !s.isMalicious) || snaps[0];
    setCurrentState(honestSnap.state);
    setConsensusHead(honestSnap.head);

    const allHalted = snaps.every((s) => s.halted);
    if (allHalted || (presetId !== "infinite" && honestSnap.halted)) {
      setHalted(true);
      setAccepted(honestSnap.accepted);
      setRunning(false);
      triggerPulse();
      clearInterval(intervalRef.current);
    }
  }, [stepCount, presetId, triggerPulse]);

  // Auto-run interval
  useEffect(() => {
    if (running) {
      intervalRef.current = setInterval(doStep, speed);
    } else {
      clearInterval(intervalRef.current);
    }
    return () => clearInterval(intervalRef.current);
  }, [running, doStep, speed]);

  const handleStart = () => {
    if (halted) handleReset();
    setRunning(true);
  };

  const handlePause = () => setRunning(false);

  const handleStep = () => {
    if (!halted) doStep();
  };

  const handleReset = () => {
    setRunning(false);
    clearInterval(intervalRef.current);
    const mgr = new ConsensusManager(preset);
    mgr.init(input);
    managerRef.current = mgr;
    setSnapshots(mgr.getSnapshots());
    setConsensusTape(mgr.nodes[0]?.tape ?? []);
    setConsensusHead(0);
    setCurrentState(preset.start);
    setConsensusLog([`[RESET] Machine reinitialized.`]);
    setRound(0);
    setHalted(false);
    setAccepted(null);
    setStepCount(0);
    setPulsing(false);
  };

  const handlePreset = (id) => {
    setPresetId(id);
    setInput(PRESETS[id].defaultInput);
  };

  const allLogs = useMemo(() => {
    const nl = snapshots.flatMap((s) => s.log.map((l) => `[N${s.id}] ${l}`));
    return [...consensusLog, ...nl].slice(-60);
  }, [snapshots, consensusLog]);

  const accentColor = preset.color;

  return (
    <>
      <style>{CSS}</style>
      <div style={{
        width: "100vw",
        height: "100vh",
        background: "#0d0d0d",
        color: "#ffffff",
        fontFamily: "'JetBrains Mono', monospace",
        display: "flex",
        flexDirection: "column",
        overflow: "hidden",
        position: "relative",
      }}>
        {/* Animated grid background */}
        <div style={{
          position: "absolute", inset: 0, pointerEvents: "none",
          backgroundImage: `
            linear-gradient(rgba(0,255,136,0.03) 1px, transparent 1px),
            linear-gradient(90deg, rgba(0,255,136,0.03) 1px, transparent 1px)
          `,
          backgroundSize: "40px 40px",
          animation: "gridScroll 8s linear infinite",
          zIndex: 0,
        }} />

        {/* Scanline effect */}
        <div style={{
          position: "absolute", inset: 0, pointerEvents: "none",
          background: "repeating-linear-gradient(0deg, transparent, transparent 2px, rgba(0,0,0,0.03) 2px, rgba(0,0,0,0.03) 4px)",
          zIndex: 1,
        }} />

        {/* ── HEADER ── */}
        <div style={{
          padding: "10px 20px",
          borderBottom: "1px solid rgba(0,255,136,0.12)",
          display: "flex",
          alignItems: "center",
          justifyContent: "space-between",
          background: "rgba(0,0,0,0.6)",
          backdropFilter: "blur(10px)",
          position: "relative",
          zIndex: 10,
          flexShrink: 0,
        }}>
          <div>
            <div style={{
              fontFamily: "'Orbitron', sans-serif",
              fontSize: 14,
              fontWeight: 900,
              color: accentColor,
              textShadow: `0 0 20px ${accentColor}`,
              letterSpacing: "0.15em",
            }}>
              DISTRIBUTED UTM
            </div>
            <div style={{ fontSize: 8, color: "#ffffff44", letterSpacing: "0.2em", marginTop: 1 }}>
              BYZANTINE FAULT-TOLERANT · 5-NODE CONSENSUS · TOC UNIT 5-6
            </div>
          </div>

          <div style={{ display: "flex", gap: 16, alignItems: "center" }}>
            <StatusBadge label="Round" value={`R${round}`} accent={accentColor} />
            <StatusBadge label="Steps" value={stepCount} accent="#ffffff88" />
            <StatusBadge label="State" value={currentState} accent={accentColor} />
            {halted && (
              <div style={{
                padding: "4px 10px",
                borderRadius: 4,
                background: accepted ? "#00ff8822" : "#ff000022",
                border: `1px solid ${accepted ? "#00ff88" : "#ff0000"}`,
                color: accepted ? "#00ff88" : "#ff4444",
                fontSize: 10,
                fontFamily: "monospace",
                letterSpacing: "0.1em",
                animation: "pulse 1.5s ease-in-out infinite",
              }}>
                {accepted ? "✓ ACCEPTED" : "✗ REJECTED"}
              </div>
            )}
          </div>

          {/* Control buttons */}
          <div style={{ display: "flex", gap: 6, alignItems: "center" }}>
            {!running ? (
              <button onClick={handleStart} disabled={halted && presetId === "infinite"} style={{
                background: "#00ff8822",
                border: "1px solid #00ff88",
                color: "#00ff88",
                borderRadius: 6,
                padding: "5px 12px",
                cursor: "pointer",
                fontFamily: "monospace",
                fontSize: 10,
                letterSpacing: "0.1em",
              }}>▶ RUN</button>
            ) : (
              <button onClick={handlePause} style={{
                background: "#ff660022",
                border: "1px solid #ff6600",
                color: "#ff6600",
                borderRadius: 6,
                padding: "5px 12px",
                cursor: "pointer",
                fontFamily: "monospace",
                fontSize: 10,
              }}>⏸ PAUSE</button>
            )}
            <button onClick={handleStep} disabled={running || halted} style={{
              background: "rgba(255,255,255,0.05)",
              border: "1px solid rgba(255,255,255,0.2)",
              color: "#ffffff88",
              borderRadius: 6,
              padding: "5px 12px",
              cursor: "pointer",
              fontFamily: "monospace",
              fontSize: 10,
            }}>⏭ STEP</button>
            <button onClick={handleReset} style={{
              background: "rgba(255,0,85,0.1)",
              border: "1px solid rgba(255,0,85,0.4)",
              color: "#ff0055",
              borderRadius: 6,
              padding: "5px 12px",
              cursor: "pointer",
              fontFamily: "monospace",
              fontSize: 10,
            }}>↺ RESET</button>
          </div>
        </div>

        {/* ── MAIN CONTENT ── */}
        <div style={{
          flex: 1,
          display: "grid",
          gridTemplateColumns: "220px 1fr 260px",
          gridTemplateRows: "1fr",
          gap: 12,
          padding: 12,
          overflow: "hidden",
          position: "relative",
          zIndex: 5,
        }}>

          {/* ── LEFT PANEL: Presets + Input ── */}
          <div style={{ display: "flex", flexDirection: "column", gap: 10, overflow: "hidden" }}>
            <GlassPanel style={{ padding: 12, flexShrink: 0 }}>
              <div style={{
                fontSize: 8,
                color: "#ffffff44",
                letterSpacing: "0.2em",
                textTransform: "uppercase",
                marginBottom: 8,
              }}>
                ◈ TOC PRESETS
              </div>
              <div style={{ display: "flex", flexDirection: "column", gap: 6 }}>
                {Object.entries(PRESETS).map(([id, p]) => (
                  <PresetButton key={id} id={id} preset={p} active={presetId === id} onClick={handlePreset} />
                ))}
              </div>
            </GlassPanel>

            <GlassPanel style={{ padding: 12, flexShrink: 0 }}>
              <div style={{
                fontSize: 8,
                color: "#ffffff44",
                letterSpacing: "0.2em",
                textTransform: "uppercase",
                marginBottom: 8,
              }}>
                ◈ INPUT CONSOLE
              </div>
              <div style={{
                display: "flex",
                alignItems: "center",
                gap: 6,
                background: "rgba(0,0,0,0.4)",
                border: `1px solid ${accentColor}33`,
                borderRadius: 6,
                padding: "4px 8px",
              }}>
                <span style={{ color: accentColor, fontSize: 10 }}>Σ:</span>
                <input
                  value={input}
                  onChange={(e) => setInput(e.target.value)}
                  onBlur={handleReset}
                  style={{
                    background: "none",
                    border: "none",
                    outline: "none",
                    color: accentColor,
                    fontFamily: "'JetBrains Mono', monospace",
                    fontSize: 12,
                    width: "100%",
                    letterSpacing: "0.1em",
                  }}
                  placeholder={preset.defaultInput}
                  spellCheck={false}
                />
              </div>
              <div style={{ fontSize: 8, color: "#ffffff33", marginTop: 6, lineHeight: 1.4 }}>
                Σ = {"{" + [...new Set(input.split(""))].join(",") + "}"}<br />
                |w| = {input.length}
              </div>
            </GlassPanel>

            {/* Speed control */}
            <GlassPanel style={{ padding: 12, flexShrink: 0 }}>
              <div style={{
                fontSize: 8, color: "#ffffff44",
                letterSpacing: "0.2em", textTransform: "uppercase", marginBottom: 8,
              }}>◈ CLOCK SPEED</div>
              <input
                type="range" min={50} max={1000} step={50}
                value={speed}
                onChange={(e) => setSpeed(Number(e.target.value))}
                style={{ width: "100%", accentColor }}
              />
              <div style={{ fontSize: 9, color: "#ffffff55", textAlign: "center", marginTop: 4 }}>
                {speed}ms / step · {Math.round(1000 / speed)} Hz
              </div>
            </GlassPanel>

            {/* Node status grid */}
            <GlassPanel style={{ padding: 12, flex: 1, overflow: "auto" }}>
              <div style={{
                fontSize: 8, color: "#ffffff44",
                letterSpacing: "0.2em", textTransform: "uppercase", marginBottom: 8,
              }}>◈ NODE STATUS</div>
              <div style={{ display: "flex", flexDirection: "column", gap: 4 }}>
                {snapshots.map((s, i) => (
                  <div key={i} style={{
                    display: "flex",
                    alignItems: "center",
                    gap: 6,
                    padding: "4px 6px",
                    borderRadius: 4,
                    background: s.isMalicious ? "rgba(255,0,85,0.08)" : "rgba(255,255,255,0.03)",
                    border: `1px solid ${s.isMalicious ? "#ff005533" : "rgba(255,255,255,0.06)"}`,
                  }}>
                    <div style={{
                      width: 6, height: 6,
                      borderRadius: 1,
                      background: s.isMalicious ? "#ff0055" : accentColor,
                      transform: "rotate(45deg)",
                      flexShrink: 0,
                      boxShadow: `0 0 6px ${s.isMalicious ? "#ff0055" : accentColor}`,
                    }} />
                    <div style={{ flex: 1 }}>
                      <div style={{ fontSize: 8, color: s.isMalicious ? "#ff005599" : "#00ff8877", letterSpacing: "0.05em" }}>
                        {s.isMalicious ? "BYZANTINE" : `NODE-${i}`}
                      </div>
                      <div style={{ fontSize: 7, color: "#ffffff44", fontFamily: "monospace" }}>
                        {s.state} · h:{s.head}
                      </div>
                    </div>
                    {s.halted && (
                      <div style={{ fontSize: 7, color: s.accepted ? "#00ff88" : "#ff6600" }}>
                        {s.accepted ? "✓" : "✗"}
                      </div>
                    )}
                  </div>
                ))}
              </div>
            </GlassPanel>
          </div>

          {/* ── CENTER: 3D Scene + Tape ── */}
          <div style={{ display: "flex", flexDirection: "column", gap: 10, overflow: "hidden" }}>
            {/* Network visualization */}
            <GlassPanel style={{ flex: 1, position: "relative", overflow: "hidden" }}>
              {/* Corner decorations */}
              {["top-left", "top-right", "bottom-left", "bottom-right"].map((corner) => (
                <div key={corner} style={{
                  position: "absolute",
                  [corner.includes("top") ? "top" : "bottom"]: 8,
                  [corner.includes("left") ? "left" : "right"]: 8,
                  width: 12, height: 12,
                  borderTop: corner.includes("top") ? `2px solid ${accentColor}66` : "none",
                  borderBottom: corner.includes("bottom") ? `2px solid ${accentColor}66` : "none",
                  borderLeft: corner.includes("left") ? `2px solid ${accentColor}66` : "none",
                  borderRight: corner.includes("right") ? `2px solid ${accentColor}66` : "none",
                }} />
              ))}

              <div style={{ position: "absolute", top: 10, left: 16, fontSize: 8, color: "#ffffff33", letterSpacing: "0.15em", textTransform: "uppercase" }}>
                ◈ BFT-5 CONSENSUS NETWORK
              </div>

              <div style={{ position: "absolute", top: 10, right: 16, fontSize: 8 }}>
                <span style={{ color: pulsing ? accentColor : "#ffffff33", transition: "color 0.3s", textShadow: pulsing ? `0 0 8px ${accentColor}` : "none" }}>
                  {pulsing ? "● CONSENSUS" : "○ PENDING"}
                </span>
              </div>

              <NetworkScene snapshots={snapshots} pulsing={pulsing} />
            </GlassPanel>

            {/* DNA Helix Tape */}
            <GlassPanel style={{ padding: 16, flexShrink: 0 }}>
              <div style={{
                display: "flex",
                alignItems: "center",
                justifyContent: "space-between",
                marginBottom: 10,
              }}>
                <div style={{ fontSize: 8, color: "#ffffff44", letterSpacing: "0.2em", textTransform: "uppercase" }}>
                  ◈ TAPE — HELIX REPRESENTATION · Γ = {"{0,1,a,b,c,X,Y,Z,□}"}
                </div>
                <div style={{ fontSize: 8, color: accentColor, fontFamily: "monospace" }}>
                  HEAD @ {consensusHead}
                </div>
              </div>
              <HelixTape tape={consensusTape} head={consensusHead} />
            </GlassPanel>

            {/* Formal definition display */}
            <GlassPanel style={{ padding: 12, flexShrink: 0 }}>
              <div style={{ fontSize: 8, color: "#ffffff33", letterSpacing: "0.15em", textTransform: "uppercase", marginBottom: 6 }}>
                ◈ FORMAL DEFINITION — M = (Σ, Γ, s, δ, H)
              </div>
              <div style={{
                fontFamily: "'JetBrains Mono', monospace",
                fontSize: 9,
                color: "#ffffff55",
                display: "grid",
                gridTemplateColumns: "1fr 1fr",
                gap: "2px 16px",
                lineHeight: 1.6,
              }}>
                <span>Σ = input alphabet</span>
                <span style={{ color: accentColor }}>s = {preset.start}</span>
                <span>Γ = tape alphabet</span>
                <span>H = {"{qAccept, qReject}"}</span>
                <span>δ: Q×Γ→Q×Γ×{"{L,R}"}</span>
                <span>|δ| = {Object.keys(preset.transitions).length} rules</span>
              </div>
            </GlassPanel>
          </div>

          {/* ── RIGHT PANEL: Transition Log + Theory ── */}
          <div style={{ display: "flex", flexDirection: "column", gap: 10, overflow: "hidden" }}>
            <GlassPanel style={{ padding: 12, flex: 1, display: "flex", flexDirection: "column", overflow: "hidden" }}>
              <div style={{
                fontSize: 8, color: "#ffffff44",
                letterSpacing: "0.2em", textTransform: "uppercase", marginBottom: 8,
                display: "flex", justifyContent: "space-between",
              }}>
                <span>◈ TRANSITION LOG</span>
                <span style={{ color: "#ffffff22" }}>{allLogs.length} events</span>
              </div>
              <TransitionLog logs={allLogs} />
            </GlassPanel>

            {/* Byzantine status */}
            <GlassPanel style={{ padding: 12, flexShrink: 0 }}>
              <div style={{ fontSize: 8, color: "#ff005566", letterSpacing: "0.2em", textTransform: "uppercase", marginBottom: 8 }}>
                ⚠ BYZANTINE FAULT TOLERANCE
              </div>
              <div style={{ fontSize: 9, color: "#ffffff55", lineHeight: 1.6, fontFamily: "monospace" }}>
                <div style={{ marginBottom: 4 }}>
                  <span style={{ color: "#ff005599" }}>NODE-2</span> is malicious.<br />
                  Fault rate: ~60% corruption.
                </div>
                <div style={{ borderTop: "1px solid rgba(255,255,255,0.06)", paddingTop: 6 }}>
                  BFT requires n ≥ 3f+1<br />
                  n=5, f=1 → <span style={{ color: "#00ff88" }}>✓ tolerates 1 fault</span><br />
                  Consensus: majority ≥ 3/5
                </div>
              </div>
            </GlassPanel>

            {/* Theory panel */}
            <GlassPanel style={{ padding: 12, flexShrink: 0 }}>
              <div style={{ fontSize: 8, color: "#ffffff44", letterSpacing: "0.2em", textTransform: "uppercase", marginBottom: 8 }}>
                ◈ THEORY NOTES
              </div>
              <div style={{ fontSize: 8, color: "#ffffff44", lineHeight: 1.7, fontFamily: "monospace" }}>
                {presetId === "anbnc" && <>
                  <span style={{ color: "#00ff8877" }}>aⁿbⁿcⁿ</span> ∉ CFL<br />
                  Proven by Pumping Lemma.<br />
                  TM uses 3-phase marking:<br />
                  X→marks a, Y→marks b,<br />
                  Z→marks c. Repeats until<br />
                  all symbols matched.<br />
                  Decidable (halts always).
                </>}
                {presetId === "palindrome" && <>
                  <span style={{ color: "#00ccff88" }}>Palindromes</span> over {"{a,b}*"}<br />
                  CFL — recognizable by PDA.<br />
                  TM uses symmetry: reads<br />
                  outermost chars, matches<br />
                  from both ends inward.<br />
                  Decidable in O(n²).
                </>}
                {presetId === "binary" && <>
                  <span style={{ color: "#ff6b0088" }}>Binary +1</span>: carry propagation.<br />
                  Scans to LSB, flips 1→0<br />
                  until reaching 0 or □.<br />
                  Overflow: 111→1000.<br />
                  Regular — even DFA can<br />
                  simulate with finite state.
                </>}
                {presetId === "infinite" && <>
                  <span style={{ color: "#ff005588" }}>Halting Problem:</span><br />
                  This TM never halts.<br />
                  By Rice's Theorem, no<br />
                  algorithm can decide<br />
                  if ANY TM halts on input.<br />
                  Undecidable (∉ REC).<br />
                  Step limit enforced here.
                </>}
              </div>
            </GlassPanel>

            {/* Chomsky hierarchy indicator */}
            <GlassPanel style={{ padding: 12, flexShrink: 0 }}>
              <div style={{ fontSize: 8, color: "#ffffff44", letterSpacing: "0.15em", textTransform: "uppercase", marginBottom: 8 }}>
                ◈ CHOMSKY HIERARCHY
              </div>
              {["REC (Decidable)", "RE (Semi-decidable)", "CSL (Type-1)", "CFL (Type-2)", "REG (Type-3)"].map((level, i) => {
                const active =
                  (presetId === "infinite" && i === 1) ||
                  (presetId === "anbnc" && i === 2) ||
                  (presetId === "palindrome" && i === 3) ||
                  (presetId === "binary" && i === 4);
                const colors = ["#00ff88", "#00ccff", "#ff6b00", "#ff00cc", "#ffcc00"];
                return (
                  <div key={level} style={{
                    fontSize: 8,
                    fontFamily: "monospace",
                    color: active ? colors[i] : "#ffffff22",
                    padding: "2px 0",
                    textShadow: active ? `0 0 8px ${colors[i]}` : "none",
                    borderLeft: active ? `2px solid ${colors[i]}` : "2px solid transparent",
                    paddingLeft: 6,
                    transition: "all 0.3s",
                  }}>
                    {active ? "▶" : "·"} {level}
                  </div>
                );
              })}
            </GlassPanel>
          </div>
        </div>
      </div>
    </>
  );
}