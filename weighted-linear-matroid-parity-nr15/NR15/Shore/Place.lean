import NR15.Shore.Gate
import NR15.Jetty.Union
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Shore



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
variable {a₁ : Layout p T m}
  {C : Matrix (Fin n) (Fin n) F}


open NR15.Tangent NR15.Wade NR15.Root.High.Logbook
open NR15.Cone
set_option maxHeartbeats 1500000
variable [NeZero n] [NeZero m]
local notation "D₀" => (revision n r p v l u x,f)
local notation "Y₀" => transition D₀
local notation "R₀" => request r p z v u Y₀
local notation "F₀" => refolded (copy R₀) S₀


theorem placed (c₀ : Masks u K T) (e₀ : Tight A w L J S K T)
    (b : Archived (layout τ) α q x θ f)
    (h : Holds A w L J S (layout τ) d v l x)
    (w₀ : Cone.Exact n x f)
    (w : Placed ν ((layout τ).restrict e₀.sub) e (copy R₀).1 (copy R₀).2.1 (copy R₀).2.2)
    (y : Names a₁ (F₀).2.1) (reg : Middle.Proper m (Branched.start (convert F₀).1 0)) :
    Record e f ((layout τ).domain (J ∆ K) T) (leafValues n x) (touch a₁ (J ∆ K)) (F₀) := by
  obtain ⟨_,h',_⟩ := b.change h c₀ e₀
  have u₀ := h'.1
  obtain ⟨p₀,p₁⟩ := Cone.spared b h c₀ e₀ w₀
  have s' : Sorted n (Y₀).2.1 := Sorted.job (D:=compileJob D₀) w₀.sorted
  obtain ⟨r₀,o₀⟩ := Cone.crop_map (R:=R₀) (S₀:=S₀) w u₀
  have dim : (F₀).1.width = m := w.assigned.size
  refine ⟨?_,⟨r₀.shape s',?_⟩,r₀.separate p₁ (guide w.maps w.names y _)⟩
  · have l₀ : f.1 = (Y₀).2.1.1 := p₀.count
    have l₁ := l₀.trans r₀.size.symm
    have z₁ (k) (d₁ : k < f.1) : Old.area n f k = e '' Old.area m (F₀).1.tape k :=
      (p₀.group k d₁).symm.trans (r₀.zone (d₁.trans_eq l₀))
    refine ⟨l₁,z₁,?_,?_⟩
    · intro k v₁ k₀
      have p := (align r₀).course (v₁.trans_eq l₁)
      rw [Nat.zero_add] at p
      obtain ⟨i,m,_⟩ := w₀.legal.named _ v₁
      refine earlier (Pine.saved p₀ v₁ ⟨v₁,?_⟩) p ⟨i,m⟩
      rintro ⟨j,r,t⟩
      exact Set.disjoint_left.mp k₀ r (List.mem_append_left _ t)
    intro k h₁ i m₁ m₂
    rw [z₁ _ h₁] at m₁
    obtain ⟨i',r,q⟩ := m₁
    have p := Cone.fees (R:=R₀) (S₀:=S₀) w u₀ i
      (o₀ k (h₁.trans_eq l₁) i (e.injective q ▸ r))
    have y₀ : (fun i : Fin n => (Y₀).1.2 i.val) =
        Spin.twist ((layout τ).used (J ∆ K) T) (fun i => x.2 i.val) :=
      h.names.negate h.mask c₀ _
    exact ((congrFun y₀ (e i)).trans (ite_eq_right m₂)).symm.trans p.symm
  intro i
  rw [← reg i]
  exact (Cedar.played dim i).symm


end NR15.Shore
