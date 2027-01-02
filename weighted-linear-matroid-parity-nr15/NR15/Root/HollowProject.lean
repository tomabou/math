import NR15.Root.HollowMatrix

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Hollow
open NR53 NR15.Run Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur

variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {K B : Matrix I I F} {S T U Q : Finset I}
    {f g x y z p : I → F} {i j k : ℕ} {l : I}
    {P R V E D : Finset ℕ} {A C : Columns F} {a b d c : Col F}
    {u : ↥P → I → F} {v : Transit.Probes P V → I → F}


theorem restore (p : Pile K Q u v (table P V C a b)) (t : Shift K Q B S x z)
    (q : ∀ l, link K x (v l) = slot P V C a b l i)
    (e : ∀ j : ↥P, d j.val = -mark u z j)
    (o : Tilt.Owned R V A C a b E D)
    (w : Best R (Pair V A a b) P)
    (g : DP.Open R V A) (r : Reach R V A a b P i) (h : Pair V C a b P) :
    Project V A a b P i d := by
  obtain ⟨d₀,h₀⟩ := w.ok.project i
  have z₀ := (project p t q e).unique h (o.project w g r h₀)
  have eq (c : Col F) : DP.read P d c = DP.read P d₀ c :=
    read_congr z₀ (fun _ _ => rfl)
  exact ⟨fun _ j => (eq _).trans (h₀.transit _ j),(eq _).trans h₀.first,
    (eq _).trans h₀.second⟩

theorem factor (p : Contacts K Q u y (fun j => c j.val)) (s : On Q z)
    (e : ∀ j : ↥P, d j.val = -mark u z j) :
    link K z y = -DP.read P d c := by
  rw [p.linked s,DP.read,← sum_attach,← sum_neg_distrib]
  exact sum_congr rfl fun j _ => by rw [e,neg_mul,neg_neg]

theorem update (t : Shift K Q B S x z)
    (p : Contacts K Q u y (fun j => c j.val)) (s : On S y)
    (e : ∀ j : ↥P, d j.val = -mark u z j)
    (r : link K x y = c i) : link B x y = act P i d c := by
  rw [← t.next _ s,link,add_dotProduct,← link,← link,r,
    factor p t.paid e,act,sub_eq_add_neg]

theorem zero_update (t : Shift K Q B S x z)
    (p : Contacts K Q u y (fun j => c j.val)) (s : On S y)
    (e : ∀ j : ↥P, d j.val = -mark u z j)
    (r : link K x y = link B x y) (k : c i = 0) : act P i d c = 0 := by
  rw [← t.next _ s,link,link,add_dotProduct,← link,← link,factor p t.paid e,
    left_eq_add,neg_eq_zero] at r
  rw [act,k,r,sub_zero]

end NR15.Root.Hollow
