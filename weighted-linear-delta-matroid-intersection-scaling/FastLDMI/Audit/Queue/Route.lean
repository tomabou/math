import FastLDMI.Audit.Queue.Lengths

/-!
# Dispatch of the recursive job queue by its first two tags

`dispatch` below is the executable equation. The caller does not need a list
size, a proof of termination, or a precomputed partition.
-/
namespace FastLDMI.Audit.Queue
open TS2 TS2.Clock
noncomputable section

variable {K T S : Type} [Field K] {a n : ℕ} {δ : MM.Bank}
    {op : Machine T S a K} {L M : Clock.Queue T a K} {Y Z : Msg a K} {x : S}

abbrev Child (S : Type) (a : ℕ) (K : Type) :=
  Msg a K → S → Pulse (Clock.Result S a K)

/-- Invoke the second child only after incorporating the first answer. -/
def reply (δ : MM.Bank) (M : Clock.Queue T a K) (g : Child S a K)
    (Y : Msg a K) (v : Clock.Result S a K) := do
  let y ← Pulse.fst v
  let p ← Pulse.snd v
  let Q ← one M
  let b ← update δ p Q Y
  let z ← g b y
  Clock.finish p z

def both (δ : MM.Bank) (L M : Clock.Queue T a K) (f g : Child S a K)
    (Y : Msg a K) (x : S) := do
  let R ← one L
  let w ← cut R Y
  let u ← Pulse.fst w
  let v ← Pulse.snd w
  let z ← f u x
  reply δ M g v z

def callPair (δ : MM.Bank) (go : Solver T S a K)
    (W : Clock.Queue T a K) (Y : Msg a K) (x : S) := do
  let current ← Pulse.ref W
  let p ← halves current
  let L ← Pulse.fst p
  let M ← Pulse.snd p
  both δ L M (go L) (go M) Y x

def pinned (δ : MM.Bank) (H : Clock.Queue T a K)
    (p : Pulse (Clock.Queue T a K × Clock.Queue T a K)) (f g : Child S a K)
    (Y : Msg a K) (x : S) := do
  let _ ← Pulse.ref H
  let v ← p
  let A ← Pulse.fst v
  let B ← Pulse.snd v
  both δ A B f g Y x

theorem pinned_eq (δ : MM.Bank) (go : Solver T S a K) (H : Clock.Queue T a K)
    (Y : Msg a K) (x : S) :
    pinned δ H (halves H) (go (halves H).val.1) (go (halves H).val.2) Y x =
    callPair δ go H Y x := by
  apply same <;>
    simp only [pinned,callPair,Pulse.bind_val,Pulse.bind_time,Pulse.ref_val,Pulse.fst,Pulse.snd]

def gate (op : Machine T S a K) (L : Clock.Queue T a K)
    (Y : Msg a K) (x : S) (cont : Unit → Pulse (Clock.Result S a K)) :=
  Pulse.inspect L (fun _ => Pulse.join x []) fun j tail =>
    Pulse.inspect tail (fun _ => do let item ← Pulse.fst j; op item Y x)
      (fun _ _ => cont ())

def dispatch (δ : MM.Bank) (op : Machine T S a K) (go : Solver T S a K)
    (L : Clock.Queue T a K) (Y : Msg a K) (x : S) :=
  gate op L Y x (fun _ => callPair δ go L Y x)

omit [Field K] in
theorem smaller (i j : Job T a K) (L : Clock.Queue T a K) :
    let W := i::j::L
    (halves W).val.1.length < W.length ∧ (halves W).val.2.length < W.length := by
  let W := i::j::L
  have h : 1 < W.length := by simp [W]
  have w : W.length ≤ 2^(W.length+1) := by
    have : W.length+1 < 2^(W.length+1) := Nat.lt_two_pow_self
    omega
  have hs : Arms.DNS.Halves W W.length (halves W).val := Arms.DNS.halves h w
  obtain ⟨u,v,z,_,_⟩ := hs
  have k := congrArg List.length u
  rw [List.length_append] at k
  change (halves W).val.1.length < W.length ∧ (halves W).val.2.length < W.length
  omega

/-- Structural implementation of the recursive equation. Its well-founded
measure occurs solely in termination proofs. `run_step` records the version
with just one inspection per encountered tag and one bisection. -/
def run (δ : MM.Bank) (op : Machine T S a K) (L : Clock.Queue T a K) : Child S a K :=
  match L with
  | [] => fun Y x => gate op [] Y x (fun _ => Pulse.join x [])
  | [i] => fun Y x => gate op [i] Y x (fun _ => Pulse.join x [])
  | i::j::tail => fun Y x =>
    let H := i::j::tail
    let p := halves H
    gate op H Y x fun _ => pinned δ H p (run δ op p.val.1) (run δ op p.val.2) Y x
termination_by L.length
decreasing_by
  · exact (smaller _ _ _).1
  · exact (smaller _ _ _).2

set_option maxHeartbeats 33000 in
theorem run_step (δ : MM.Bank) (op : Machine T S a K)
    (L : Clock.Queue T a K) (Y : Msg a K) (x : S) :
    run δ op L Y x = dispatch δ op (run δ op) L Y x := by
  rw [run.eq_def]
  cases L with
  | nil => rfl
  | cons i L =>
    cases L with
    | nil => rfl
    | cons j tail =>
      let H := i::j::tail
      change gate op H Y x (fun _ => pinned δ H (halves H) _ _ Y x) = _
      rw [pinned_eq]
      rfl

end
end FastLDMI.Audit.Queue
