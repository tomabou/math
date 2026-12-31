import Rank2.Forest.Bristle
import Rank2.Forest.CanvasRead
import Rank2.Forest.TurnBanks

/-! Supplementary column embeddings from the current normalized
row basis. Components with no local primary pivots do not use the
elimination budget. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Bristle
open Elim Code Run Polynomial Thin Internal Space
open scoped Classical

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K] [DecidableEq K]
    {m p k n c h w : ℕ} {ε D : ℝ} {P : ℕ[X]} {A : Wire}
    {Y : Memory m p} {e : I → Line m} {y : Bank A I (Line m)}
    {x : A K} {g : Gauge K} {U : Matrix I (Line m) K}

abbrev Index (Y : Memory m p) := Y.nodes → Choice (Line m)

structure Certified (Y : Memory m p) (k : ℕ) (e : I → Line m)
    (U : Matrix I (Line m) K) (r : Index Y) : Prop where
  bound : ∀ i, (r i).1 ≤ Fintype.card (InsideRows (block (Y.forest.set i)) e)
  empty : ∀ i ∉ Ballot.targets Y k, (r i).1 = 0
  hits : ∀ i ∈ Ballot.targets Y k,
    Space.Hits (supplement (block (Y.forest.set i)) e U) (r i).2

omit [DecidableEq I] in
theorem selectOn (hs : Supplied m k c P) (Y : Memory m p) (e : I → Line m)
    (y : Bank A I (Line m)) :
    ∃ q : Finset Y.nodes → Select A (Index Y),
    ∀ (K : Type) [Field K] [DecidableEq K] [DecidableEq I] (g : Gauge K) (x : A K)
      (h : ℕ) (U : Matrix I (Line m) K), Reduced e U → Delivers g y x U 4 h → 2 ≤ h →
      Selects g (q (Ballot.targets Y k)) x (Certified Y k e U) (Fintype.card I*c) (P.eval (m+k+h)) := by
  let B := fun i : Y.nodes => block (Y.forest.set i)
  let T := fun i => InsideRows (B i) e
  let a := fun i => (fun (t : T i) j => Turn.off (B i) y t.val j)
  choose f hf using fun i => hs (T i) A (a i)
  let mask : Finset Y.nodes → Y.nodes → Select A (Choice (Line m)) :=
    fun S i => if i ∈ S then f i else .label (blank _)
  let q := mask (Ballot.targets Y k)
  refine ⟨fun S => Flow.collect (mask S),?_⟩
  intro K _ _ _ g x h U hr hy hh
  let Ok := fun i (v : Choice (Line m)) =>
    v.1 ≤ Fintype.card (T i) ∧ (i ∉ Ballot.targets Y k → v.1 = 0) ∧
      (i ∈ Ballot.targets Y k → Space.Hits (supplement (B i) e U) v.2)
  have hu (i : Y.nodes) : Selects g (q i) x (Ok i) (Fintype.card (T i)*c)
      (P.eval (m+k+h)) := by
    unfold q mask
    split
    · next hi =>
      have ht := (block_bound hr (Y.forest.set i)).trans
        (Nat.mul_le_mul_left 2 (Ballot.target.mp hi).2)
      have ha := ((Turn.off_ok hy hh (B i)).rows (U := T i) Subtype.val id)
      exact (hf i ht K g x h _ ha).change fun _ hv =>
        ⟨hv.1,fun hn => (hn hi).elim,fun _ => hv.2⟩
    · next hi =>
      exact Selects.label ⟨Nat.zero_le _,fun _ => rfl,fun he => (hi he).elim⟩
  have ht := Selects.collect (F := q) (U := Ok) (v := fun i => Fintype.card (T i)*c) hu
  rw [← Finset.sum_mul] at ht
  exact (ht.weaken (Nat.mul_le_mul_right _ (total_bound _ _ Y.cover.apart)) le_rfl).change
    fun _ hz => ⟨fun i => (hz i).1,fun i => (hz i).2.1,fun i => (hz i).2.2⟩

omit [DecidableEq I] in
theorem select (hs : Supplied m k c P) (Y : Memory m p) (e : I → Line m)
    (y : Bank A I (Line m)) :
    ∃ q : Select A (Index Y),
    ∀ (K : Type) [Field K] [DecidableEq K] [DecidableEq I] (g : Gauge K) (x : A K)
      (h : ℕ) (U : Matrix I (Line m) K), Reduced e U → Delivers g y x U 4 h → 2 ≤ h →
      Selects g q x (Certified Y k e U) (Fintype.card I*c) (P.eval (m+k+h)) := by
  obtain ⟨q,hq⟩ := selectOn hs Y e y
  exact ⟨_,hq⟩

end Rank2.Forest.Bristle

