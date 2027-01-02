import NR15.Tier.SrAwake

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Small.Screen
open NR53 Finset Matrix NR53.Skew NR53.Skew.Hubs NR53.Wedge
open NR53.Phys NR53.Front NR53.Front.Look NR53.Phys.Uncut
variable {F : Type} [Field F] [DecidableEq F] {n a m : ℕ}
  {I : Type*} {T : I → ℝ} {z y : Cabinet F} {f g : Grid F}
  {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)}
  {A C : Matrix (Fin n) (Fin n) F}
  {M : (Fin n → F) →ₗ[F] (Fin n → F)} {root : Fin n → Fin n}
  {w : Look R z P}
open NR53.Repair NR53.Repair.Actual
variable {c d : Command F} {u : Mem F} {x : Fin n → F} {k : ℕ}
variable {K L G : Matrix (Fin n) (Fin n) F} {price delay : Fin n → ℤ}
  {α t : ℤ} {color : Fin n → Bool} {W : (Fin n → F) →ₗ[F] (Fin n → F)}
  {s : Bundle F} {probe : ℕ → Fin n → F}
open NR53.Wedge.Spin NR53.Phys.Reader NR53.Branched NR53.Branched.Refill
variable {V X Y : Type} [Fintype V] [Fintype X] {pivot : Fin n}
  {times : V → ℤ} {arm : V → Fin n → F} {τ : Reprice.Task X n}
  {q r₀ : Fin n → Y} {π p : Fin n → ℤ} {κ : Replace.Packet F}
  {β : Spin.Structure (Fin n)} {labels : Mem ℕ} {fees : Mem ℤ}
variable {Q : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {H₀ : Form F (Fin n → F)} {g₀ : Fin n → Fin n} {G₀ : Fin n → FamilyOut F (Fin n)}
  {file : Refill.File F} {budget : ℕ}
variable {σ : Fin n → ℤ} {r : Bool}

def short (n a : ℕ) (κ : Replace.Packet F) (H : Form F (Fin n → F)) : Mem (Grid F) :=
  fun o => rectangle a n (memo n a κ H o)

theorem read_short {o : ℕ} {W₀ : Set (Fin n)} {H₁ : Form F (Fin n → F)}
    (v : (Branched.orderTag n κ).Readout ((Branched.orderTag n κ).motion H₀) o W₀ H₁) :
    StoredAt n a (short n a κ H₀) o W₀ H₁ := by
  intro i h l j u
  rw [short,rectangle_in _ l j.isLt]
  exact read_memo v i h l j u

theorem bounded {H : Form F (Fin n → F)} :
    Bounded (localInput (page n a labels fees κ (short n a κ H)) u α budget) := by
  intro i j v
  change a ≤ i ∨ n ≤ j at v
  change short n a κ H κ.1 i j = _
  rcases v with v|v
  · rw [short,rectangle,tab_out _ _ v]
  unfold short rectangle
  by_cases e : i < a
  · rw [tab_in _ _ e]
    exact tab_out _ _ v
  rw [tab_out _ _ (le_of_not_gt e)]

theorem open_short (k : Kept (Branched.orderTag n κ).Known r 0 β π p σ Q A₀)
    (num : κ.1 = β.nodes) (blank : Blank β H₀) :
    Orders (page n a labels fees κ (short n a κ (forestForm H₀ A₀))) r 0 β π p σ Q A₀ :=
  (k.routes num blank).1.map (fun _ _ _ _ _ h => read_short h)

set_option maxHeartbeats 700000 in
theorem short_page (k : Kept (Branched.orderTag n κ).Known r 0 β π p (tones n a) Q A₀)
    (num : κ.1 = β.nodes) (blank : Blank β H₀)
    (pairs : respects (Recording.label τ) β) (cost : Tolls τ π)
    (lab : ∀ i, labels i.val = (Recording.label τ i).val) (base : ∀ i, π i = fees i.val) :
    ∃ γ T' g G₀, Equivalent β γ ∧
      Tops (page n a labels fees κ (short n a κ (forestForm H₀ A₀)))
        (physical (forestForm H₀ A₀)) (Recording.label τ) π p κ.1 γ A₀ T' g G₀ := by
  obtain ⟨γ,T',e,t,q,_⟩ := (open_short (a:=a) (labels:=labels) (fees:=fees) k num blank).orient
    (paired k.taped.built pairs) (sign_odd _)
  obtain ⟨g,G₀,u⟩ := Refill.complete q (Reader.binary τ) lab (named t) (fee_parity t cost)
    (fun i _ => base i) (fun _ _ => rfl) (num.trans e.nodes.symm) (e.blank blank)
  exact ⟨_,_,_,_,e,u⟩


end NR15.Small.Screen

