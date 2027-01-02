import NR15.Cone.Firm
import NR15.Cedar.Reset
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


variable [NeZero n] {x' : Tableau F}

def touch (a : Layout p S n) (V : Selection p) (i : Fin n) := i ∈ a.order V

theorem guard (y : Exact n x f)
    (s : Laurel.Preserved n (proxy x f) (proxy x' g) (Pine.plain n f μ)) :
    Pine.Separate n g μ := by
  have t : f.1 = g.1 := s.count
  have p (k) (e : k < g.1) : Old.area n g k = Old.area n f k := s.group k (e.trans_eq t.symm)
  intro k e l c w d a
  have r := c.trans e
  have u : k ∈ Pine.plain n f μ := by
    refine ⟨e.trans_eq t.symm,?_⟩
    rintro ⟨i,i₀,q⟩
    exact w i ((p _ e).symm ▸ i₀) q
  have v : l ∈ Pine.plain n f μ := by
    refine ⟨r.trans_eq t.symm,?_⟩
    rintro ⟨i,i₀,q⟩
    exact w i (d.symm ▸ ((p _ r).symm ▸ i₀)) q
  exact c.ne (y.distinct l v.1 k u.1 ((p _ r).symm.trans (d.symm.trans (p _ e)))
    ((s.same _ v).pin.trans (a.symm.trans (s.same _ u).pin.symm)))

local notation "B₀" => (revision n r p v l u x,f)
local notation "Y₀" => transition B₀
local notation "φ₀" => touch a (J ∆ K)

theorem spared (b : Archived a α q x θ f) (g : Holds A w L J S a d v l x)
    (c : Masks u K T) (e : Tight A w L J S K T) (w₀ : Exact n x f) :
    Laurel.Preserved n (proxy x f) (Laurel.after B₀) (Pine.plain n f φ₀) ∧
    Pine.Separate n (Y₀).2.1 φ₀ := by
  have p := Laurel.changed b g c e (initial w₀ φ₀)
    (fun k d i j y => d.2 ⟨i,j,y⟩)
  exact ⟨p,guard w₀ p⟩

theorem unaffected (b : Archived a α q x θ f) (g : Holds A w L J S a d v l x)
    (c : Masks u K T) (e : Tight A w L J S K T)
    (s : ∀ i : Fin n, x.1.2.1 i.val = true ↔ i.val < b₀) :
    ∀ i ∈ α.zone, ¬ (φ₀) i → ((Y₀).1.1.2.1 i.val = true ↔ i.val < b₀) := by
  intro i m r₁
  have h : i ∉ a.used (J ∆ K) T := by
    rw [Layout.used,List.mem_append,a.single]
    rintro (h|⟨j,_,k⟩)
    · exact r₁ h
    rw [b.sites.zone] at m
    obtain ⟨u',p⟩ := m
    exact a.apart _ _ (p.trans k.symm)
  have s₀ : (Y₀).1.1.2.1 i.val = x.1.2.1 i.val := Restart.stable g c e h
  rw [s₀]; exact s i


end NR15.Cone
