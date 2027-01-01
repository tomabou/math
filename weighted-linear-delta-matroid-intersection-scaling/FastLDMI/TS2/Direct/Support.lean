import FastLDMI.TS2.Direct.Real

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global Global.Finder Global.Badge
noncomputable section
namespace Direct

open Genuine
variable {V U G W K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    [Fintype G] [DecidableEq G] {g : V → G} {h : Heads g} {k : V}
    {T : Table V K} {R : Table.Tables g K} {d : Finset V} {r f : V → K}
    {s : Shelf h K} {u : Record V K} {l : ℤ} {B : Matrix V V K}
    {p : ∀ i, s.Label i} {C : Change V K} {a : Arms.Allowed g}
    {pass : (∀ i, Ports h K i) → Prop}

def allP (g : V → G) : Arms.Allowed g := fun _ => (· ⊆ univ)

theorem all_at (g : V → G) : allOf (allP g) = (· ⊆ univ) := by
  funext d
  exact propext (iff_of_true (fun _ => subset_univ _) (subset_univ _))

theorem pass_iff (o : Open s R) (c : Context (tests h K) pass) :
    pass (s.flags.virtual p) ↔
      Arms.Real (offer h R (allP g)) pass (s.flags.supports p) := by
  constructor
  · exact realize h s R (fun i => (o i).1) c
  rintro ⟨x,u,t⟩
  obtain ⟨y,v,b⟩ := c.replace u (fun i q => q = s.flags.virtual p i)
    (by
      intro i r z
      obtain ⟨a,e,w⟩ := (o i).1.actual _ (p i).property
      have j : proposal (h i) (R i) (· ⊆ univ) ((s.item i).pick (p i).val) (x i) := t i
      exact ⟨_,rfl,(w r).mp ((proposal_same j e).mp z)⟩)
  exact (funext b) ▸ v

theorem neutral (u : Join g R h B k f l)
    (v : Firm k ((Table.node g R B k f).rise k l)) (m : Open s R)
    (ok : accepts h (slide (tight (Table.join g R).q B)) (s.flags.virtual p)) :
    s.selected p = ∅ := by
  have b := (pass_iff m (accepts_context (slide_iso (tight_alt u.alt _)) h)).mp ok
  have z : s.mask (s.selected p) = ∅ := u.real_neutral v (a:=allP g) (by
    rw [s.mask_at,s.selected_inj (Shelf.read_ok (Shelf.allowed p))]; exact b)
  exact Shelf.mask_empty (Shelf.allowed p) z

end Direct

end
end FastLDMI.TS2
