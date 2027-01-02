import NR15.Cone.Capture
import NR15.Cone.Lamp
import NR15.Contact.Fit
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Cone

open NR53 NR53.Front NR53.Phys NR53.Phys.Reader NR53.Phys.Reader.Collect NR53.Branched
open NR53.Branched.Refill NR53.Branched.Restart NR53.Wedge NR53.Repair.Actual Old NR15.Canopy
open NR53.Wedge.Spin NR15.Vote
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n m d o b r p h : ℕ}
  {A : Mat F r p} {w : Fin p → ℤ} {J K : Selection p}
  {S T : Selection r} {L : Prices r h}
  {τ : Reprice.Task (Ordinary.Name p S) n}
  {i j k : Fin n} {x : Tableau F}
  {t : Replace.Packet F} {π s q : Fin n → ℤ}
  {P₀ : FamilyOut F (Fin n)}
  {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α : Spin.Structure (Fin n)}
  {l u : Ordinary.Answer} {v : Addr}
  {z : Depot F} {d₀ : Packing.IndexStack F} {a : Layout p S n}
  {c : Mem F} {e : Fin m ↪ Fin n}
  {y : Refill.File F} {pack : Package F}
open NR15.Cedar NR53.Branched.Restitch
variable {f g : Replace.Packet F} {Z : Set (Fin m)} {G : Set (Fin n)}
  {μ : Fin n → Prop} {φ : Fin m → Prop} {b₀ b₁ : ℕ} {θ : Bool}
  {R : Request F} {ν : Reprice.Task (Ordinary.Name p T) m}
variable {ν₀ : Reprice.Task (Ordinary.Name p S) m} {S₀ : Postorder.Split.Table}
set_option quotPrecheck false


open NR53.Repair.Actual.Middle
variable [NeZero n] [NeZero m] {a₁ : Layout p T m}
  {C U : Matrix (Fin n) (Fin n) F}
  {V : Matrix (Fin m) (Fin m) F} {R₁ : Grid F × Grid F}

variable {N H Q : ℕ} {mask : Mem Bool} {grid : Grid F}
open NR53.Skew

local notation "X₁" => revision n r p v l u x
local notation "D₁" => (X₁,f)
local notation "Y₁" => transition D₁
local notation "Q₁" => request r p z v u Y₁
local notation "A₁" => refolded (copy Q₁) S₀
local notation "hit₁" => touch a (J ∆ K)
local notation "raw₁" => Arch.run (instruction X₁) (sentRows n d H x f mask grid) (Contact.order Q₁)

set_option maxHeartbeats 1300000 in
theorem launch (c₀ : Masks u K T) (t₀ : Tight A w L J S K T)
    (h₀ : Holds A w L J S a d v l x) (b : Archived a α q x θ f)
    (s₀ : ∀ i : Fin n, x.1.2.1 i.val = true ↔ i.val < d)
    (z₀ : Placed ν (a.restrict t₀.sub) e (copy Q₁).1 (copy Q₁).2.1 (copy Q₁).2.2)
    (c : Lamps n d N H Q x f hit₁ mask grid) :
    ∃ V : Matrix (Fin m) (Fin m) F, Handoff.Twin (Contact.rows Q₁) m V raw₁ ∧
      Repair.transport ((Reel.uncharged f hit₁ f.1).submatrix e e) V = readable m (A₁).1.table := by
  obtain ⟨o,y⟩ := Contact.holds h₀
  obtain ⟨B,p₀,j,_⟩ := o.pivot h₀.cost t₀
  have run := h₀.names.valid h₀.mask c₀ o y t₀
  have enc : Flip.Encodes (Q₁).2.1.1 B
      (switched (leafBits n x) (a.used (J ∆ K) T).reverse) := Flip.correct run p₀ j.alt
  obtain ⟨w,z₁⟩ := capture (R:=Q₁) (S₀:=S₀) z₀ enc
  obtain ⟨D,l,g⟩ := c.rowsSent
  obtain ⟨Z,t,r',p⟩ := protects b (J ∆ K) T
  have v' : ∀ i, leafBits n x i = true ↔ i.val < d := s₀
  have h := c.given
  have a₀ := h.ordered
  have o₁ : Reel.Orderly n f := ⟨a₀.localAt,a₀.monotone,a₀.unit⟩
  have s₁ {k} (a : k < f.1) : Spur.Proper n d f k := by
    have p := h.proper a
    exact ⟨p.addr,p.pivot,p.diag,p.inside,p.color⟩
  have k : Graded (Reel.uncharged f hit₁ f.1) (leafBits n x) id :=
    Reed.paint s₁ v' le_rfl
  have q₀ := Arch.live run p₀ j.alt k g l v' w (Reed.unit (f:=f) o₁ le_rfl)
    t p (fun i m => z₁ _ (r' m))
  have e' : Contact.size Q₁ = m := z₀.assigned.size
  have eq : Contact.order Q₁ =
      ((m,Contact.rows Q₁),Contact.silence Q₁,Contact.address Q₁) := by rw [← e']; rfl
  rw [eq]
  exact q₀


end NR15.Cone
