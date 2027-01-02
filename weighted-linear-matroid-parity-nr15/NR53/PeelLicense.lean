import NR53.PeelArchive
import NR53.PeelBill

/-! Expose a valid logical exchange request whose archive contains only wide records on the real pairs. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Restart
open Matrix Finset Skew Skew.Hubs Wedge Front Phys Refill
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n m d o b r p h : ℕ}
  {A : Mat F r p} {w : Fin p → ℤ} {J K : Selection p}
  {S T : Selection r} {L : Prices r h}
  {τ : Reprice.Task (Ordinary.Name p S) n}
  {i j k : Fin n} {x : Tableau F}
  {C B : Matrix (Fin n) (Fin n) F} {H D₀ : Form F (Fin n → F)}
  {f g : Fin n → Fin n} {π s q t : Fin n → ℤ}
  {P₀ Q₀ : FamilyOut F (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α β : Spin.Structure (Fin n)}
  {G R₀ : Fin n → FamilyOut F (Fin n)}
  {l u : Ordinary.Answer} {v : Addr}
variable {z : Depot F} {d₀ : Packing.IndexStack F} {a : Layout p S n}
open Phase
variable {y : ArchiveOut F}
variable {m₀ : Bool} {t : Replace.Packet F}
open Postorder
variable {D Y : Postorder.Job F} {g₀ : Fin n ≃ Fin D.width} {u₀ : Fin n ≃ Fin Y.width}
  {Z W : List (Fin n)} {cut len : ℕ → ℕ} {lag : Grid ℤ}

section
open Reduce.Peel

def normalized (z : Depot F) (x : Tableau F) :=
  Reduce.Peel.clean z.1.1.1.1.1 x (initialArchive z)

def revised (n r p : ℕ) (v : Addr) (l u : Ordinary.Answer) (z : Depot F) (x : Tableau F) :=
  orderJob (revision n r p v l u (normalized z x).1) (normalized z x).2

set_option maxHeartbeats 1600000 in
theorem eligible (f : Archived (layout τ) α q x m₀ t)
    (g : Holds A w L J S (layout τ) d v l x) (c : Masks u K T)
    (e : Tight A w L J S K T) (h : Filed τ C s z)
    (tw : Twin (layout τ) (shades n x)) (co : Colors τ x) :
    Licensed (orderJob (revision n r p v l u x) t) (Equiv.refl (Fin n)) (shades n x)
      ((layout τ).order (J ∆ K)) := by
  obtain ⟨⟨P₀,A₀,H₀,j⟩,_,_,b⟩ := traced_after f g c e h tw co
  refine ⟨_,_,_,_,_,_,_,_,j,?_⟩
  intro Y u₀ cut len lag y w
  exact b.reuses j y (w.broad j y)

set_option maxHeartbeats 1800000 in
theorem normalized_license (a₀ : Branched.Full A w L J S l (z,x,v) d₀)
    (c : Masks u K T) (e : Tight A w L J S K T) :
    let n := z.1.1.1.1.1
    ∃ τ : Reprice.Task (Ordinary.Name p S) n,
      Reduced A w L J S (layout τ) z.1.1.1.1.2 v l (nowPrice n z) (initialArchive z)
        (normalized z x) ∧
      Licensed (revised n r p v l u z x) (Equiv.refl (Fin n)) (shades n x)
        ((layout τ).order (J ∆ K)) := by
  obtain ⟨n,τ,C,s,h,g,_,m⟩ := a₀.shared
  obtain ⟨N,_,_,_,_,_,_,_,_,_,_,k⟩ := a₀.ready
  have y : N = n := k.length.symm.trans h.filed.length
  subst N
  have t : Quotes.Exact z.1.1.1.1.1 (start z 0) x.2 := a₀.split
  dsimp only
  rw [h.filed.length] at t ⊢
  obtain ⟨α,a,_⟩ := h.archive k m t
  have tw : Twin (layout τ) (shades n x) := m.axes.symm ▸ m.pair
  have b : Reduced A w L J S (layout τ) z.1.1.1.1.2 v l (nowPrice n z) (initialArchive z)
      (normalized z x) := by
    rw [normalized,h.filed.length]
    exact a.peeled g tw
  obtain ⟨β,r₀⟩ := b.2.1
  exact ⟨τ,b,eligible r₀ b.1 c e h.filed tw (colors (x:=x) k h.filed a₀.sparse m)⟩

end

/-! Charge the raw archive extraction, classification and the rectangular publication before the fast internal update. This separate expense is linear in the uncompressed record count. -/
def openPrice (z : Depot F) (x : Tableau F) := opening z + Reduce.Peel.area x.1

end NR53.Branched.Restart
