import NR53.DuoBound
import NR53.BalanceAlign
import NR53.TieLabEconomyDirectory
import NR53.TieLabOldScene
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Coat
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Old
open Finset Matrix Module Skew Skew.Hubs Front Wedge Wedge.Spin Phys Classical Packing
open Phys.Bands Wedge.Spin.Fold Phys.Reader Branched Branched.Reduce
open Postorder Postorder.Split Contacts.Remap
variable {F : Type} [Field F] [DecidableEq F] {n m k l o d t : ℕ}
  {κ κ' : Replace.Packet F} {lit : Mem Bool} {γ : Fin n → Bool}
  {x : Postorder.Job F} {δ : Postorder.Split.Table}
  {ys xs : List (Slip F (Fin n))} {a b c : Slip F (Fin n)}
  {v w : Stamp n} {L : Set (Fin n)} {i j : Fin n}


theorem linked_pair (q : Ribbon γ L (v::w::xs.map Bands.stamp))
    (e : v.1 = w.1) (b : ¬Tiny v.1) :
    linked γ w.2 v.2 := by
  have h := (q.inside (b:=w) (by simp)).1
  have y := q.pair (.cons_cons _ (List.singleton_sublist.mpr
    (List.mem_cons_self ..))) (e.symm ▸ h : w.2 ∈ v.1) h
  exact y.2 (wide_of_shape h (e ▸ b)) (fun _ x _ => e ▸ x)

theorem linked_line {u : Stamp n} (q : Ribbon γ L [v,w,u])
    (e : v.1 = u.1) (b : ¬Tiny v.1) (r : γ v.2 = γ u.2) :
    v.1 = w.1 ∧ v.2 = w.2 := by
  have h := (q.inside (b:=u) (by simp)).1
  have s := (q.inside (b:=w) (by simp)).1
  have y := q.spine (.refl _) (e.symm ▸ h : u.2 ∈ v.1) h
  have z := q.pair (.cons v (.refl _)) s (e ▸ (y.1 s) : w.2 ∈ u.1)
  have t : v.1 = w.1 := Set.Subset.antisymm (e.symm ▸ z.1) y.1
  have p := y.2 (wide_of_shape s (t ▸ b)) (fun _ x _ => t ▸ x)
  have u₀ := z.2 (wide_of_shape h (e ▸ b)) (fun _ x _ => e ▸ (y.1 x))
  refine ⟨t,?_⟩
  rcases p with g|⟨g,h⟩
  · exact g.symm
  rcases u₀ with c|⟨_,l⟩
  · rw [r,c,g] at h;contradiction
  rw [g] at l;contradiction

theorem no_loop (q : Ribbon γ L (xs.map Bands.stamp)) (f : Firm xs)
    (p : [v,w].Sublist (xs.map Bands.stamp))
    (e : v.1 = w.1) (b : ¬Tiny v.1) (r : γ v.2 = γ w.2) : False := by
  induction xs with
  | nil => simp at p
  | cons a xs ih =>
    rw [Firm] at f
    rw [List.map_cons] at p q
    rcases List.sublist_cons_iff.mp p with h|⟨u,y,h⟩
    · exact ih (q.sub (.cons _ (.refl _))) f.2 h
    obtain ⟨rfl,rfl⟩ := List.cons.inj y
    cases xs with
    | nil => simp at h
    | cons c xs =>
      apply f.1 c xs rfl
      rw [List.map_cons] at q h
      rcases List.singleton_sublist.mp h |> List.mem_cons.mp with rfl|k
      · have z := linked_pair q e b
        rcases z with g|⟨g,h⟩
        · exact ⟨g.symm,e⟩
        rw [r,g] at h;contradiction
      have t := q.sub (.cons_cons _ (.cons_cons _ (List.singleton_sublist.mpr k)))
      have g := linked_line t e b r
      exact ⟨g.2,g.1⟩

end NR15.Coat
