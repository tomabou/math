import FastLDMI.HI.Code.Shell

/-! # Deterministic shortest uncolored augmentation

For arbitrary alternating input, the routine either proves that no
two-terminal augmentation exists, or returns one of minimum real-pair
cardinality together with the complete frozen shell and grade bounds.
Its exact cost is that of the same scalar program on the same input.
-/
set_option maxHeartbeats 1200000
namespace FastLDMI.HI.Code
open LDMI Finset Sum

abbrev Input (T I K : Type) := Mat (Axes T I) K
abbrev Output (T I R K : Type) := Option (Victory T I × Frozen T I R K)

variable {T I R : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
    [Fintype T] [Fintype I] [Fintype R] (z : Schedule T I R)
    (K : Type) [Field K] [DecidableEq K]

local notation "N" => size T I R
local notation "S" => Session T I R K
local notation "J" => Input T I K

def totalBound (a : J) := captureTime z K a + 100 +
  match z.capture a with
  | none => 0
  | some (_,s) => exportTime z K s

def shortest : Plan z K (fun a : J => z.shortest a) (totalBound z K) := by
  let hit := Cell.right z K J (Victory T I × S)
  let f := hit.snd.plan.seq (exportShell z K)
  let out := (hit.fst.plan.pair f).use .present
  let miss := Cell.op (A := J) (z := z) (K := K) (.absent (B := Victory T I × Frozen T I R K))
  apply ((capture z K).option miss.plan out).fit
  · intro x
    simp only [Schedule.shortest]
    rcases z.capture x with _|⟨w,s⟩ <;> rfl
  intro x
  simp only [totalBound,Atom.ticks]
  rcases z.capture x with _|⟨w,s⟩ <;> simp only [←Nat.add_assoc] <;> ring_nf <;> omega

def time := (shortest z K).time

def exec (a : J) (out : Output T I R K) (ticks : ℕ) : Prop :=
  out = z.shortest a ∧ ticks = time z K a

theorem program : Run z K z.shortest (time z K) := (shortest z K).run

theorem deterministic (a : J) :
    ∃! r : Output T I R K × ℕ, exec z K a r.1 r.2 := by
  refine ⟨(z.shortest a,time z K a),⟨rfl,rfl⟩,?_⟩
  intro p h
  exact Prod.ext h.1 h.2

theorem bound (room : 2 * Fintype.card I < Fintype.card R)
    (a : J) (alt : Alt a) : time z K a ≤ 36000000*N^2 := by
  apply ((shortest z K).le _).trans
  have first := capture_bound (z := z) room alt
  have pos : 0 < N^2 := pow_pos size.pos _
  unfold totalBound
  cases e : z.capture a with
  | none => dsimp only; omega
  | some p =>
    rcases p with ⟨w,s⟩
    have c := z.captured room alt
    rw [e] at c
    obtain ⟨_,_,ok,paid⟩ := c
    have := export_bound ok paid
    dsimp only
    omega

theorem runtime (room : 2 * Fintype.card I < Fintype.card R) :
    ∃ t, Run z K (fun a : J => z.shortest a) t ∧
      ∀ a, Alt a → Certified a (z.shortest a) ∧ t a ≤ 36000000*N^2 :=
  ⟨time z K,program z K,fun a h => ⟨z.certified room h,bound z K room a h⟩⟩

theorem complete (room : 2 * Fintype.card I < Fintype.card R) (a : J) (alt : Alt a) :
    ∃ out t, exec z K a out t ∧ Certified a out ∧ t ≤ 36000000*N^2 :=
  ⟨_,_,⟨rfl,rfl⟩,z.certified room alt,bound z K room a alt⟩

/-- Reserve length is twice the number of real pairs plus one. -/
abbrev Bank (I : Type) [Fintype I] := Fin (2 * Fintype.card I + 1)

def standard (tt : Axis T) (ii : Axis I) : Schedule T I (Bank I) :=
  ⟨tt,ii,.fin _ ⟨2,0,0,1⟩⟩

omit [DecidableEq T] [DecidableEq I] in
theorem enough : 2 * Fintype.card I < Fintype.card (Bank I) := by
  rw [Fintype.card_fin]; exact Nat.lt_succ_self _

omit [DecidableEq T] [DecidableEq I] in
theorem size_standard : size T I (Bank I) ≤ 3*(Fintype.card (Axes T I) + 1) := by
  simp only [size,V,Axes,Bank,Fintype.card_sum,Fintype.card_fin]
  omega

theorem standard_runtime (tt : Axis T) (ii : Axis I) :
    let z := standard tt ii
    ∃ t, Run z K (fun a : J => z.shortest a) t ∧
      ∀ a, Alt a → Certified a (z.shortest a) ∧
        t a ≤ 324000000*(Fintype.card (Axes T I)+1)^2 := by
  let b := standard tt ii
  refine ⟨time b K,program b K,fun a alt =>
    ⟨b.certified enough alt,(bound b K enough a alt).trans ?_⟩⟩
  have h := Nat.pow_le_pow_left (size_standard (T := T) (I := I)) 2
  apply (Nat.mul_le_mul_left 36000000 h).trans
  exact le_of_eq (by ring)

end FastLDMI.HI.Code
