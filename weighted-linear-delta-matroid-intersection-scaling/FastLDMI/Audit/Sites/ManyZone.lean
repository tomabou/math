import FastLDMI.Audit.Sites.PlantZone
import FastLDMI.Audit.Sites.Many

/-!
The many-source operation depends on just the specified rectangle of
source cells. The charged reply, its future evaluations and all future
recoveries are unchanged by arbitrary contents outside this rectangle.
-/

open Matrix Finset LDMI
namespace FastLDMI.Audit.Sites
open Arms Arms.Dag Arms.Coordinates

variable {V K : Type} [DecidableEq V] [Field K] {d : Axis V}
    {s u : Finset V} {h : V → V} {B : Matrix V V K} {f : V → K}
    {n k j m : ℕ}

open Arms.TJ
variable {N : List (Bundle V K)} {U : List (TF.Entry V K)} {A : Type} {C R : V → V → K}
    {x : V} {xs l : List V} {g : V → K} {D : Finset V} {u : V → V}

theorem ReadsEach.gather (p : ReadsEach s U)
    (e : ∀ i ∈ l, ∀ j ∈ s, C i j = R i j) (n : ℕ) :
    gatherRows n U C l = gatherRows n U R l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp e
    rw [gatherRows,gatherRows,p.fill a,ih b]

theorem panel_local (p : ReadsEach s (Loom.flat (blocks N)))
    (e : ∀ i ∈ x::l, ∀ j ∈ s, C i j = R i j) (n : ℕ) (B : Matrix V V K)
    (D : Finset V) (u : V → V) :
    panelRows B s D u x l C N n = panelRows B s D u x l R N n := by
  simp only [panelRows,stage_exact,p.gather e n]

variable [Fintype V] [DecidableEq K] {y : Many.Extended.Reply V K}

omit [DecidableEq K] in
theorem ReadsEach.wide (p : ReadsEach s U) (e : ∀ i ∈ s, f i = g i)
    (xs : List V) (D : Finset V) (W : List (Dag.Label (Lane.Idx A (Fin n)) K))
    (mask : ℕ → Bool) :
    coverRows xs D (Coat.skip mask) (queryRows U W) f =
      coverRows xs D (Coat.skip mask) (queryRows U W) g := by
  have a := Coat.clear_spec D f xs
  have b := Coat.clear_spec D g xs
  have r : ∀ i ∈ s, drop (xs.toFinset ∩ D) f i = drop (xs.toFinset ∩ D) g i := by
    intro i t
    simp only [drop,e i t]
  simp only [coverRows,queryRows,a.1,a.2,b.1,b.2,p.fill r n]
  rfl

theorem SolveRows.locality (c : Fintype.card V ≤ 2^k)
    (q : SolveRows h B k xs D u C l y m)
    (v : Ready d xs) (a : Clean h B xs.toFinset) (r : TJ.Sparse h B xs.toFinset D u) :
    (∀ f g, AgreeRows xs f g → y.eval f = y.eval g) ∧
    ∀ R, (∀ i ∈ l, AgreeRows xs (C i) (R i)) → SolveRows h B k xs D u R l y m := by
  cases q with
  | nil => exact ⟨fun _ _ _ => rfl,fun _ _ => .nil⟩
  | @cons x l P N b t w y p h j =>
    obtain ⟨g,up⟩ := p.exact v
    obtain ⟨L,n,b₀,d₀,m₀,_⟩ := Seed.split d a r ((card_le_univ _).trans c)
    obtain ⟨rfl,rfl⟩ := g.same b₀
    have z := h.locality c (s:=xs.toFinset) (d:=d) (fun X e =>
      let b : X.site ∈ Sites.project P := List.mem_map_of_mem e
      ⟨up _ e,(m₀ _ b).input,(d₀.march.member b).2.1⟩)
    constructor
    · intro f g e
      cases j with
      | @run W mask q t =>
        have w := z.wide (f:=f) (g:=g) (fun i p => e i (List.mem_toFinset.mp p))
          xs (erased D u xs.toFinset) W mask
        simp only [answerRows,panelRows,stage_exact]
        exact w
    intro R e
    refine .cons p h ?_
    rw [← panel_local z (C:=C) (R:=R)
      (fun i u j v => e i u j (List.mem_toFinset.mp v))]
    exact j

end FastLDMI.Audit.Sites
