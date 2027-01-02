import NR15.Tier.MdRead
import NR15.Tier.LgAccount
import NR15.Root.MdPrep
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Thaw
open Matrix Finset Module Skew Substitute Substitute.Pool Wedge.Recover
open NR53.Recovery NR53.Branched
open NR53.Wedge.Spin.Deferred.Ledger
open NR53.Wedge.Spin.Deferred.Nested
open NR53.Recovery.Mid.Fir
open scoped Classical
variable {F V : Type} [Field F] [DecidableEq F] [Fintype V] [DecidableEq V]
  {n k v : ℕ} {δ : ℝ} {J : Type*} {T : J → ℝ}
  {B : Base V n} {D : V → Act F n} {d : Desk F} {u : Supply F}
  {Γ : V → Upper (Fin n)} {O : V → FamilyOut F (Fin n)}
  {U : V → Wedge.Ext F (Fin n → F) ≃ₗ[F] Wedge.Ext F (Fin n → F)}
  {H : Form F (Fin n → F)} {root : Fin n → Fin n} {s : Fin n → Bool}
  {solver : Book.Solver F} {C : ℕ}

def visit (u : Supply F) (d : Desk F) (i : ℕ) : CutInput F :=
  ((d.task.2.2 i).1,page u (d.task.2.2 i).1.2)
def task (u : Supply F) (d : Desk F) : Blocks.Task F :=
  (d.task.1,u.1.1,tab (visit u d 0) u.1.1 (visit u d))

structure Arrival (n : ℕ) (u : Supply F) (d : Desk F) (B : Base V n)
    (D : V → Act F n) (Γ : V → Upper (Fin n))
    (U : V → Wedge.Ext F (Fin n → F) ≃ₗ[F] Wedge.Ext F (Fin n → F))
    (O : V → FamilyOut F (Fin n)) (k : ℕ) (s : Fin n → Bool)
    (H : Form F (Fin n → F)) (root : Fin n → Fin n) : Prop where
  wake : ReadyLog n u root
  closed : Closing d (.refl _) B D k s H
  zones : ∀ g, (Γ g).zone = B.area g
  branches : ∀ g, Fragment n u root (Γ g) (B.axis g) B.side (B.price g) (O g) (U g)

theorem Arrival.access (r : Arrival n u d B D Γ U O k s H root) (g : V) :
    (task u d).2.2 (pins D g).val =
      (((d.log.leaf (B.axis g).val).1.1,(B.axis g).val),page u (B.axis g).val) := by
  change tab (visit u d 0) u.1.1 (visit u d) _ = _
  rw [tab_in _ _ ((pins D g).isLt.trans_eq r.wake.plan.width.symm)]
  simp only [visit,r.closed.access]

theorem Arrival.fits (r : Arrival n u d B D Γ U O k s H root) :
    FitsArea (offers B D Γ U O) B.area := by
  refine ⟨?_,B.apart⟩
  intro g J x y z j m
  obtain ⟨X,w⟩ := z.2
  refine ⟨j,?_,rfl⟩
  rw [← r.zones]
  exact w.inside _ ((w.labels j).mpr ⟨j,m,rfl⟩)

def online (u : Supply F) := 64 * (u.1.1 + (u.1.2.1+u.1.2.1) + 1)

variable (r : Arrival n u d B D Γ U O k s H root)
include r

theorem admission (g : V) (w : Fin u.1.2.1)
    (m : Ticket r.wake.plan w (Γ g).zone (B.axis g) B.side (B.price g)
      (Nested.physical (Γ g).zone (U g) (O g))) :
    let y := (task u d).2.2 (pins D g).val
    ∃ l, Issued y (Nested.physical (Γ g).zone (U g) (O g))
      (r.wake.plan.forest (some w)) (B.area g) (D g).touched (B.price g) B.side
      (B.axis g) (pins D g) l (D g).map (D g).form (D g).tight := by
  rw [r.access g,r.zones g]
  obtain ⟨l,t,e⟩ := m.issue
  rw [r.zones g] at t
  rw [r.zones g] at e
  rw [r.zones g] at m
  refine ⟨l,r.closed.valid g,(r.closed.stored.localData g).matrix,rfl,m.empty,t,?_,e⟩
  exact r.wake.plan.width

def feesAt (r : Arrival n u d B D Γ U O k s H root) (w : V → Fin u.1.2.1) (δ : ℝ)
    (i : ℕ) : ℝ :=
  ∑ g, if (pins D g).val = i then
    ((task u d).2.2 (pins D g).val).1.1.charge +
      Mid.balance (9/4+δ) (r.wake.plan.forest (some (w g))) else 0

theorem chargeAt (w : V → Fin u.1.2.1) (δ : ℝ) (g : V) :
    feesAt r w δ (pins D g).val =
      ((task u d).2.2 (pins D g).val).1.1.charge +
      Mid.balance (9/4+δ) (r.wake.plan.forest (some (w g))) := by
  rw [feesAt,sum_eq_single g]
  · exact ite_eq_left rfl
  · intro j _ ne
    exact ite_eq_right fun e => ne (r.closed.unique (Fin.ext e))
  simp

def Tickets (r : Arrival n u d B D Γ U O k s H root) (w : V → Fin u.1.2.1) :=
  ∀ g, Ticket r.wake.plan (w g) (Γ g).zone (B.axis g) B.side (B.price g)
    (Nested.physical (Γ g).zone (U g) (O g))

theorem enter_book {w : V → Fin u.1.2.1} (a : Tickets r w) (δ : ℝ) :
    Thaw.Stored δ (online u) (task u d) (feesAt r w δ)
      (pins D) B.area (fees B) (hues B) (offers B D Γ U O) H := by
  refine ⟨r.closed.layout,r.closed.table.outside rfl,r.wake.plan.width,?_⟩
  intro g
  obtain ⟨l,e⟩ := admission r g (w g) (a g)
  refine ⟨_,_,_,_,_,_,_,_,_,_,e,rfl,rfl,?_,(chargeAt r w δ g).ge,?_⟩
  · unfold offers
    rw [physical_send]
    rfl
  rw [Plan.forest,Mid.Fir.width,online,r.wake.plan.width]

end NR53.Wedge.Spin.Deferred.Thaw

