import NR53.PressReady
import NR53.RestitchSerial
import NR53.RestitchAfter

/-! Rebuilding the search data after deleting redundant two-axis nodes and updating the remaining postorder archive. -/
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
open Postorder.Split
variable {ι : Type*} {δ : ℝ} {Y₀ : Sheet F}

abbrev Pressed (F : Type) := Tableau F × Replace.Packet F

def dispatch (y : Sheet F) (o : Pressed F) : Request F :=
  let k := y.2.1
  (((y.1.1.1.1.1.1,k.1.1,k.1.2.1),k.2.1,y.1.1.1.1.2.1,k.2.2.2.2),o)

def sent (y : Sheet F) := dispatch y (press y)

theorem sent_eq :
    sent (sheet r p z v l u x) =
      request r p z v u (transition (revision z.1.1.1.1.1 r p v l u (normalized z x).1,
        (normalized z x).2)) := rfl

set_option maxHeartbeats 2000000 in
theorem after_press_numbered (a₀ : Branched.Full A w L J S l (z,x,v) d₀)
    (c : Masks u K T) (e : Tight A w L J S K T) :
    let d := sent (sheet r p z v l u x)
    Rebuilt A w L K T u (refresh d) ∧ (copy d).1.rows ≤ z.1.1.1.1.2 ∧
      (copy d).1.width ≤ z.1.1.1.1.1 ∧ Restitch.Numbered (refresh d).1 (refresh d).1.width (serial d) := by
  obtain ⟨n,τ,C,s,h,g,_,m⟩ := a₀.shared
  obtain ⟨N,_,_,_,_,_,_,_,_,_,_,k⟩ := a₀.ready
  have y : N = n := k.length.symm.trans h.filed.length
  subst N
  have t : Quotes.Exact z.1.1.1.1.1 (start z 0) x.2 := a₀.split
  dsimp only
  rw [sent_eq,h.filed.length]
  rw [h.filed.length] at t
  obtain ⟨α,a,_⟩ := h.archive k m t
  have tw : Twin (layout τ) (shades n x) := m.axes.symm ▸ m.pair
  have b : Reduced A w L J S (layout τ) z.1.1.1.1.2 v l (nowPrice n z) (initialArchive z)
      (normalized z x) := by
    rw [normalized,h.filed.length]
    exact a.peeled g tw
  obtain ⟨β,r₀⟩ := b.2.1
  obtain ⟨q',r',_⟩ := r₀.change b.1 c e
  obtain ⟨unit,t₀,gray⟩ := colors k h.filed a₀.sparse m
  let y := transition (revision n r p v l u (normalized z x).1,(normalized z x).2)
  have loc := locates (y:=y) h.filed b.1.names c e.sub
  have lit (j : ↥T) : y.1.1.2.1 (((layout τ).restrict e.sub).unit j).val = true :=
    (stable b.1 c e (not_unit _ _ e.sub j)).trans (unit ⟨j.val,e.sub j.property⟩)
  have gray' (j : ↥T) : y.1.1.2.1 (injectName τ e.sub (.inr j,true)).val = t₀ :=
    (stable b.1 c e (not_gate τ _ _ ⟨j.val,e.sub j.property⟩)).trans (gray _)
  have m₀ := loc.rebuild lit ⟨t₀,gray'⟩ (b.1.next c e) r'.1 (b.1.twins tw c e)
  have p₀ := loc.numbered lit ⟨t₀,gray'⟩ (r₀.sites.restrict e.sub) (r₀.played b.1 c e)
  exact ⟨m₀.1,m₀.2.1,m₀.2.2.1,p₀⟩

theorem after_press_ordered (a₀ : Branched.Full A w L J S l (z,x,v) d₀)
    (c : Masks u K T) (e : Tight A w L J S K T) :
    let d := sent (sheet r p z v l u x)
    Rebuilt A w L K T u (refresh d) ∧ (copy d).1.rows ≤ z.1.1.1.1.2 ∧
      (copy d).1.width ≤ z.1.1.1.1.1 ∧ Restitch.Priority (refresh d).1 (refresh d).1.width := by
  have h := after_press_numbered a₀ c e
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.priority⟩

theorem after_press (a₀ : Branched.Full A w L J S l (z,x,v) d₀)
    (c : Masks u K T) (e : Tight A w L J S K T) :
    let d := sent (sheet r p z v l u x)
    Rebuilt A w L K T u (refresh d) ∧ (copy d).1.rows ≤ z.1.1.1.1.2 ∧
      (copy d).1.width ≤ z.1.1.1.1.1 := by
  have h := after_press_ordered a₀ c e
  exact ⟨h.1,h.2.1,h.2.2.1⟩

end NR53.Branched.Restart
