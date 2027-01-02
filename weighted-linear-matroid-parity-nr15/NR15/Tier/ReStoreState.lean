import NR15.Tier.RdItems
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Thaw.Fast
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

open NR53.Recovery.Mid.Fir.Fast NR15.Tier.Track
variable {O₀ : V → FamilyOut F (Fin n)}
  {Q : V → Tagged F (Fin n) (Fin n)} {Δ : Finset (Fin n)}
  {b : Wedge.Ext F (Fin n → F)} {S : Set V}
  {w : V → Fin u.1.2.1} {m t : V → ℕ}

variable {x : NR53.Recovery.Mid.Fir.Fast.Deck F} {h : Kit n u}


def visit (x : NR53.Recovery.Mid.Fir.Fast.Deck F) (d : Desk F) (i : ℕ) : CutInput F :=
  ((d.task.2.2 i).1,NR53.Recovery.Mid.Fir.Fast.page x (d.task.2.2 i).1.2)
def task (x : NR53.Recovery.Mid.Fir.Fast.Deck F) (d : Desk F) : Blocks.Task F :=
  (d.task.1,x.1.2,tab (visit x d 0) x.1.2 (visit x d))

def online (n bands : ℕ) := 64 * (n+n+(2*bands+2*bands)+1)

def feesAt (h : Kit n u) (x : NR53.Recovery.Mid.Fir.Fast.Deck F) (d : Desk F) (D : V → Act F n)
    (w : V → Fin u.1.2.1) (δ : ℝ) (i : ℕ) : ℝ :=
  ∑ g, if (pins D g).val = i then
    ((task x d).2.2 (pins D g).val).1.1.charge +
      Mid.balance (9/4+δ) (h.graph.side (w g)) else 0

def Tickets (h : Kit n u) (x : NR53.Recovery.Mid.Fir.Fast.Deck F) (w : V → Fin u.1.2.1)
    (B : Base V n) (Γ : V → Upper (Fin n))
    (U : V → Wedge.Ext F (Fin n → F) ≃ₗ[F] Wedge.Ext F (Fin n → F))
    (O₀ : V → FamilyOut F (Fin n)) :=
  ∀ g, NR53.Recovery.Mid.Fir.Fast.Ticket h x (w g) (Γ g).zone (B.axis g) B.side
    (B.price g) (Nested.physical (Γ g).zone (U g) (O₀ g))

variable (r : Arrival n u d B D Γ U O k s H root) (pl : Placed h x)
include r pl

theorem access (g : V) :
    (task x d).2.2 (pins D g).val =
      (((d.log.leaf (B.axis g).val).1.1,(B.axis g).val),NR53.Recovery.Mid.Fir.Fast.page x (B.axis g).val) := by
  change tab (visit x d 0) x.1.2 (visit x d) _ = _
  rw [tab_in _ _ ((pins D g).isLt.trans_eq pl.width.symm)]
  simp only [visit,r.closed.access]

theorem admission (g : V) (w : Fin u.1.2.1)
    (q : NR53.Recovery.Mid.Fir.Fast.Ticket h x w (Γ g).zone (B.axis g) B.side (B.price g)
      (Nested.physical (Γ g).zone (U g) (O₀ g))) :
    let y := (task x d).2.2 (pins D g).val
    ∃ l, Issued y (Nested.physical (Γ g).zone (U g) (O₀ g))
      (h.graph.side w) (B.area g) (D g).touched (B.price g) B.side
      (B.axis g) (pins D g) l (D g).map (D g).form (D g).tight := by
  rw [access r pl g,r.zones g]
  obtain ⟨l,t,e⟩ := q.issue
  rw [r.zones g] at t e q
  exact ⟨l,r.closed.valid g,(r.closed.stored.localData g).matrix,rfl,q.empty,t,pl.width,e⟩

theorem chargeAt (w : V → Fin u.1.2.1) (δ : ℝ) (g : V) :
    feesAt h x d D w δ (pins D g).val =
      ((task x d).2.2 (pins D g).val).1.1.charge +
      Mid.balance (9/4+δ) (h.graph.side (w g)) := by
  rw [feesAt,sum_eq_single g]
  · exact ite_eq_left rfl
  · intro j _ ne
    exact ite_eq_right fun e => ne (r.closed.unique (Fin.ext e))
  simp

theorem enter_book (a : Tickets h x w B Γ U O₀) (δ : ℝ) :
    Thaw.Stored δ (online n h.k) (task x d) (feesAt h x d D w δ)
      (pins D) B.area (fees B) (hues B) (offers B D Γ U O₀) H := by
  refine ⟨r.closed.layout,r.closed.table.outside rfl,pl.width,?_⟩
  intro g
  obtain ⟨l,e⟩ := admission (O₀:=O₀) r pl g (w g) (a g)
  refine ⟨_,_,_,_,_,_,_,_,_,_,e,rfl,rfl,?_,(chargeAt r pl w δ g).ge,?_⟩
  · unfold offers
    rw [physical_send]
    rfl
  rw [Schedule.side,h.graph.width,online]

end NR53.Wedge.Spin.Deferred.Thaw.Fast
