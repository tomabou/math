import FastLDMI.Blocking.Route.Layout

/-! Numerical interface between the column table and a physical tail.
A source label has a distinct singleton axis. The currently usable
positions are exactly those sources and the live table's transit bands. -/

namespace FastLDMI.Blocking.Route
open LDMI Finset Matrix Arms Arms.Dag Arms.TF Polar
open scoped symmDiff Matrix
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {h : V → V} {B C : Matrix V V K} {f g x y z : V → K}
  {s t u q D F U N : Finset V} {p r a b j l : V}
  {E E' : List (Arms.Slot V K)}
variable {I : Type} [Fintype I] [LinearOrder I]
  {A : I → I → K} {S L P Q R W : Finset I}
  {v : I → V → K} {d : I → Finset V} {tgt left right : I → K}
  {i k m n c e : I} {X Y : Band I V K} {G H J : List (Band I V K)}
variable {src : I → V}


def socket (A : I → I → K) (S : Finset I) (i : I) : Board I K :=
  (fun k => A k i,fun k => hide S (A k))

structure Window (h : V → V) (B : Matrix V V K) (s : Finset V) (p r : V)
    (G : List (Band I V K)) (v : I → V → K) (d : I → Finset V)
    (src : I → V) (A : I → I → K) (S L : Finset I) (left right : I → K) : Prop
    extends Layout h B s p r G v d where
  start : S ⊆ L
  outside : ∀ i ∈ S, src i ∉ s
  unique : ∀ i ∈ S, ∀ k ∈ S, src i = src k → i = k
  coverage : Available (L \ S) G
  members : ∀ X ∈ G, X.via ⊆ L \ S
  upper : Tri A
  screen : ∀ i ∈ S, Screen B (B (src i)) v G (socket A S i)
  end₁ : ∀ i ∈ S, ∀ k ∈ S,
    Reflect B (B (src i)) (B (src k)) G (pack S i k left) (Star.unitVec K p)
  end₂ : ∀ i ∈ S, ∀ k ∈ S,
    Reflect B (B (src i)) (B (src k)) G (pack S i k right) (Star.unitVec K r)

namespace Window
variable (z₀ : Window h B s p r G v d src A S L left right)
include z₀

omit [Fintype I] in
theorem distinct (a : i ∈ S) (b : k ∈ S) (n : i ≠ k) : src k ≠ src i :=
  fun e => n (z₀.unique _ a _ b e.symm)

omit [Fintype I] in
theorem inlet (a : i ∈ S) (b : X ∈ G) (n : k ∈ X.full) :
    A k i = B (src i) ⬝ᵥ v k := by
  obtain ⟨J,H,t⟩ := List.append_of_mem b
  exact (z₀.screen _ a).line J X H t k n

omit [Fintype I] in
theorem via_eq (_ : i ∈ S) (b : k ∈ S) (m : n ∈ L \ S) :
    TF.cols (socket A S i) v (B (src k)) n = pack S i k (A n) := by
  obtain ⟨X,j,t⟩ := z₀.coverage _ m
  exact Col.ext rfl (z₀.inlet b j (Band.mem t)).symm rfl

omit [Fintype I] in
theorem ordered (i k : I) : Dag.Ordered (TF.cols (socket A S i) v (B (src k))) := by
  intro n m u
  change hide S (A n) m = 0
  simp [hide,z₀.upper _ _ u]

theorem compare_iff (l : P ⊆ L) (e : P ∩ S = {i,k}) (n : i ≠ k) :
    Works A S P left right ↔
    ∃ E, Virtual B v G (P \ S) E ∧ Passes B p r (src i) (src k) E := by
  have a : i ∈ S := (mem_inter.mp (show i ∈ P ∩ S by simp [e])).2
  have b : k ∈ S := (mem_inter.mp (show k ∈ P ∩ S by simp [e])).2
  have s := z₀.screen _ a
  have h := z₀.end₁ _ a _ b
  have r := z₀.end₂ _ a _ b
  have u := z₀.ordered i k
  have q : Available (P \ S) G := fun _ x => z₀.coverage _ (sdiff_subset_sdiff l Subset.rfl x)
  have t (w : Col I K) :
      Through (TF.cols (socket A S i) v (B (src k))) (P \ S) w ↔
      Through (fun m => pack S i k (A m)) (P \ S) w := by
    refine ⟨fun y => ⟨y.1,?_⟩,fun y => ⟨y.1,?_⟩⟩
    · intro m g
      exact (congrArg w.eval (z₀.via_eq a b (sdiff_subset_sdiff l Subset.rfl g))).symm.trans
        (y.2 _ g)
    intro m g
    exact (congrArg w.eval (z₀.via_eq a b (sdiff_subset_sdiff l Subset.rfl g))).trans
      (y.2 _ g)
  constructor
  · intro y
    exact render u s z₀.align h r (fun _ m _ => q _ m) (fun _ m _ => q _ m)
      (fun w f => y.two e n w ((t _).mp f))
  rintro ⟨E,v,g⟩
  exact of_two e n (fun w f => v.two g u s z₀.align h r w ((t _).mpr f))

end Window
end
end FastLDMI.Blocking.Route
