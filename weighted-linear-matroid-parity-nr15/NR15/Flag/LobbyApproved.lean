import NR15.Flag.LobbyRates
import NR15.Tier.TiJournal


set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Lobby
open NR53 Finset Skew Skew.Hubs Wedge Phys Front
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle Veil Veil.Release
open NR53.Branched NR53.Branched.Refill NR53.Branched.Restart
open NR53.Wedge.Spin NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested
open Phys.Reader
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {r p n h k : ℕ} {A : Mat F r p}
    {w : Fin p → ℤ} {J K : Selection p} {S S₀ T : Selection r}
    {L : Prices r h} {a : Layout p S n} {e : Reprice.Task (Ordinary.Name p S₀) n}
    {s : S ⊆ S₀} {c d : Upper (Fin n)} {α β : Spin.Structure (Fin n)}
    {f ρ φ : Fin n → Fin n} {π q τ σ η : Fin n → ℤ}
    {Q : FamilyOut F (Fin n)}
    {E A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
    {δ l l' : ℤ} {j i : Fin n} {P : Set (Fin n)}


open Mixed Branched.Rescan.Period

theorem site_info (w : c.FitsLeaves π σ) (z : c.Lasting ρ σ)
    (e : Mixed.Spacious c) (v : c.Site l α) :
    (Upper.cut l α).FitsLeaves π σ ∧ (Upper.cut l α).Lasting ρ σ ∧ ¬TwoAxes α.zone := by
  induction c with
  | real => exact v.elim
  | cut =>
    obtain ⟨rfl,rfl⟩ := v
    refine ⟨w,z,?_⟩
    rintro ⟨i,j,b⟩
    exact e i j (fun k u => b k u)
  | merge _ _ a b =>
    exact v.elim (a w.1 z.1 e.1) (b w.2 z.2 e.2)
  | rise _ _ a => exact a w z e v

theorem PayIn.even (t : PayIn c f π q) (x : c.Site l α)
    (g : part f j = α.zone) (w : (Upper.cut l α).FitsLeaves π σ) :
    (Upper.cut l' α).FitsLeaves q σ := by
  refine ⟨w.1,?_,w.2.2⟩
  intro i b k y
  have m := w.2.1 i b k y
  have h := t.stretched (x.zone b) (j:=j) ((Set.ext_iff.mp g i).mpr b)
  have u := t.stretched (x.zone y) (j:=j) ((Set.ext_iff.mp g k).mpr y)
  simp only [stretch] at h u
  split_ifs at * <;> omega

def Partners (a : Layout p S n) (c : Upper (Fin n)) (μ : Fin n → Fin n) :=
  ∀ i b, a.leg (i,b) ∉ c.hidden → μ (a.leg (i,b)) = a.leg (i,!b)

theorem approved {μ : Fin n → Fin n}
    (pa : Partners a c μ)
    (t : PayIn c f π q) (h : Labels f ρ c)
    (w : c.FitsLeaves π σ) (z : c.Lasting ρ σ) (e : Mixed.Spacious c) :
    Approved (menu a c π q σ) f μ q σ c.zone := by
  constructor
  · intro j i _ b y _ u
    obtain ⟨v,d,g,z₁,z₂⟩ := y
    have x := t.bill b v u
    refine ⟨d,by omega,?_⟩
    obtain ⟨k,u₁,rfl,rfl⟩ := v
    exact ⟨pa k u₁ z₁,by simpa using pa k (!u₁) z₂⟩
  intro j l' α _ v _ u
  obtain ⟨l,x,_⟩ := v
  obtain ⟨b,last,y⟩ := site_info w z e x
  refine ⟨t.even x u b,?_,y⟩
  intro i y
  rw [(named h x y).1]
  exact last i y

end NR15.Flag.Lobby

