import Rank2.Large.ChunkStart

/-! Measured rows consist of every current bucket projection and
one additional panel of the true left endpoint. The buckets alone
give separation. All rows factor through the same ambient quotient. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large.Measure
open Matrix Finset Module Run Code Chunks

variable {m n l : ℕ} {I U C T K : Type} [Field K]
  [Fintype I] [Fintype C] [Fintype U] [Fintype T] [DecidableEq I] [DecidableEq U]
  {L : Matrix I (Line m) K} {V : Submodule K (T → K)}
  {S W : Finset (Fin m)} {J : Finset U} {Z : Finset I} {M : Matrix I I K} {P : Matrix U U K}
  {Y A : C × Bool → Matrix U (Line m) K} {F : C × Bool → Finset U} {p : Zones (Fin m)}
  {k : Keys (Fin m) U l} {b : Marking (Fin m) (Line m) C}
  {f : I ↪ Fin n × U} {c : Fin n}

abbrev Width (C U : Type) := ((C × Bool) × U) ⊕ U

def stack (Y : C × Bool → Matrix U T K) (B : Matrix U T K) : Matrix (Width C U) T K :=
  fromRows (pile Y) B

omit [Fintype T] [DecidableEq U] in
theorem contains (Y : C × Bool → Matrix U T K) (B : Matrix U T K) (i : C × Bool) :
    ∃ D, Y i = D*stack Y B :=
  Rows.factor (Rows.of_entry (fun j => (Rows.self (stack Y B)).entry (.inl (i,j))))

omit [Fintype T] [DecidableEq U] in
theorem final_panel {Y : C × Bool → Matrix U T K} {B : Matrix U T K}
    (h : Rows (stack Y B) V) : Rows B V :=
  Rows.of_entry (fun j => h.entry (.inr j))

omit [Fintype C] in
theorem via (h : Indexed k b S L A) (hy : Dense.State A Y F (coords W))
    (hp : Chart P J (space (part f c L) (coords W)))
    (hm : Chart M Z (space L (coords W))) :
    ∃ D, stack Y (P * part f c L) = D * (M*L) := by
  choose R hR using h.via_chart hy hm
  have hh := hp
  rw [part_via f c L] at hh
  refine ⟨fromRows (pile R) (P * part f c (1 : Matrix I I K)),?_⟩
  rw [Matrix.fromRows_mul,pile_mul,← hh.pass hm,← part_via f c L]
  exact congrArg (fun B => stack B (P * part f c L)) (funext hR)

theorem active_free (h : Indexed k b S L A) (hy : Dense.State A Y F (coords W))
    (hp : p.Ready k b S F Y) (hb : ∀ x ∈ S, (b.tag x).1 = x)
    (hm : Chart M Z (space L (coords W))) :
    Disjoint p.active W := by
  rw [disjoint_left]
  intro i hi hw
  have ht : b.tag i ∈ coords W := (in_coords ..).mpr (by rw [hb _ (hp.sub hi)]; exact hw)
  apply hp.tested.left_nonzero (h.via_chart hy hm) hi
  rw [Matrix.col_mul_eq_mulVec_col]
  exact hm.kills _ (col_in_space L ht)

theorem transfer (h : Indexed k b S L A) (hy : Dense.State A Y F (coords W))
    (hp : p.Ready k b S F Y) (hb : ∀ x ∈ S, (b.tag x).1 = x)
    (hm : Chart M Z (space L (coords W))) (hl : Chart P J (space (part f c L) (coords W))) :
    Separate p (stack Y (P * part f c L)) ∧
      Disjoint p.active W ∧ ∃ D, stack Y (P * part f c L) = D * (M*L) :=
  ⟨hp.separate hb (contains _ _),active_free h hy hp hb hm,via h hy hl hm⟩

variable {g : Gauge K} {v N : ℕ}

omit [Fintype C] [DecidableEq I] in
theorem short (ha : ∀ i, Small g v (A i)) (hy : Dense.State A Y F (coords W))
    (hl : Small g v L) (hv : 2 ≤ v)
    (hp : Chart P J (space (part f c L) (coords W)))
    (hu : Fintype.card U ≤ N) (ht : Fintype.card (Line m) ≤ N) :
    Small g (Residual.scalarH N v) (stack Y (P * part f c L)) := by
  have hm := part_small hl hv f c
  have hh := (hp.small (generated_space hm _) hu).mul hm hu hu ht
  rintro (⟨i,j⟩|i) t
  · exact hy.small ha hu ht i j t
  · exact hh i t

abbrev Raw (C U T : Type) := Both (Dense.Family (C × Bool) U T) (Mat U T)

def render : Code (Raw C U T) (Mat (Width C U) T) :=
  matrix fun i j =>
    match i with
    | .inl (c,u) => get (.atIdx .fst c) u j
    | .inr u => get .snd u j

omit [DecidableEq U] in
theorem render_ok [DecidableEq K] (Y : C × Bool → Matrix U T K) (B : Matrix U T K)
    (g : Gauge K) :
    Reads g render (Dense.lift Y,B) (stack Y B)
      (matCost (Fintype.card (Width C U)) (Fintype.card T) 6) 0 := by
  apply matrix_meets
  rintro (⟨i,j⟩|i) t
  · exact ⟨rfl,le_rfl,le_rfl⟩
  · exact ⟨rfl,show 4 ≤ 6 by decide,le_rfl⟩

end Rank2.Large.Measure
