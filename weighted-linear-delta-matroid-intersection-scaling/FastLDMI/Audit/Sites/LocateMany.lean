import FastLDMI.Audit.Sites.Locate

/-!
Combined cost of the two recovery loops, following a single recovered
symbol and collecting its child selections. `π` is the designation
array already built during source installation.
-/

open Matrix Finset LDMI
namespace FastLDMI.Audit.Sites
open Arms Arms.Dag Arms.Coordinates

variable {V K : Type} [DecidableEq V] [Field K] {d : Axis V}
    {s u : Finset V} {h : V → V} {B : Matrix V V K} {f : V → K}
    {n k j m : ℕ}

open Arms.TJ Arms.TJ.Lane
variable {A : Type} [Fintype A] [LinearOrder A] [DecidableEq K]

inductive LookupMany (axis : Axis A) (o : Order (Idx A (Fin n))) (π : A → V)
    (J : V → Board (Fin n) K) (H : Fin n → Fin n → K)
    (W : List (Dag.Label (Idx A (Fin n)) K)) (U : List (TF.Entry V K)) :
    ℕ → List V × V → ℕ → Prop
  | run {k l r S x a i t y b} :
    l = seekList k W → l.result = some r →
    Recover o (TJ.Queue.feed π J H) r S x →
    b = reach axis S → b.result.1 = some a →
    r.1.2 = pos i → Children (insert i b.result.2) 0 U t y →
    LookupMany axis o π J H W U k (t,π a)
      (l.time+b.time+steps [
      .read,.read,.jump,.read,.read,.jump,.read,.read,.jump,.read,
      .write,.write,.read,.read,.jump,.read,.read,.jump,.write,.write]+x+y)

omit [DecidableEq V] in
theorem lookupMany_iff {axis : Axis A} {o : Order (Idx A (Fin n))} {π : A → V}
    {J : V → Board (Fin n) K} {H : Fin n → Fin n → K}
    {W : List (Dag.Label (Idx A (Fin n)) K)} {U : List (TF.Entry V K)} {q : List V × V} :
    LookupMany axis o π J H W U k q m ↔ FetchRows axis o π J H W U k q m := by
  constructor
  · intro z
    cases z with
    | run e a b h y p i =>
      subst_vars
      obtain ⟨j,rfl,rfl⟩ := seekList_at.mp a
      rw [seekList_exact,reach_exact]
      rw [reach_exact] at y i
      exact .run b y p (children_iff.mp i)
  intro z
  cases z with
  | @run e S x a i t y b u p r =>
    have z := LookupMany.run (U:=U) (W:=W) (o:=o) (axis:=axis) (π:=π) (J:=J) (H:=H)
      rfl (seekList_at.mpr ⟨e,rfl,rfl⟩) b (reach_exact _ _).symm u p (children_iff.mpr r)
    rw [seekList_exact] at z
    exact z

end FastLDMI.Audit.Sites
