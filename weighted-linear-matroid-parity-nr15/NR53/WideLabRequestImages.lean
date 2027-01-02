import NR53.WideLabRequestSystem
import NR53.GroveAnswers

/-! Exact support lookup at a given upper or lower record. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Ledger.Masks
open Finset Matrix Skew Postorder.Split Contacts.Remap.Runs
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n m k b t j o p r q i : ℕ} {X Y : Type} {ι : Type*} {T U : ι → ℝ} {w : Ids}
  {f : Mem ℕ} {g : Mem Bool} {d : Table}
local notation "pt" => Postorder.Split.cut
variable {z : Sheet}
variable {a₀ : Raw}
open Agenda Pack
open Replace.Adaptive
variable {s : Script} {x y : Grid F}
variable {a : Raw} {F₀ : Mem (ℤ × ℤ)} {prices : Mem ℤ}
  {τ : Mem ℤ} {χ : Fin m → ℤ} {g₀ : Mem ℤ}
  {μ : Strip} {u : Mem ℕ} {δ : ℝ}
variable {Δ : Set (Fin m)} {e : Fin m ↪ Fin n} {idx : Mem ℕ} {κ ω : Replace.Packet F}
  {ξ : Fin n → ℤ} {Z : List (Fin m)} {A : Set (Fin n)} {x₀ : Upper (Fin m)}
  {V : Type} [Fintype V] [DecidableEq V] {j₁ : V → Fin m} {B : Base V n}
variable {κ₁ : Archive F (Fin m)} {κ₀ : Archive F (Fin n)}
  {α : Spin.Structure (Fin m)} {l₀ : ℤ} {ρ : Fin m → Fin m}
  {D : V → Act F n} {π₁ : Fin m → ℤ}
open Columns
variable {γ : V → Spin.Structure (Fin n)} {base : V → ℕ}
  {x₁ : Agenda.Files} {W : V → ℤ}
variable {g₁ g₂ : V} {h₁ : ℕ}

section
variable (v : System a x₁ r p e B j₁ γ base κ ω Δ x₀ D ρ π₁)

section

include v

theorem System.top (b : k < κ.1) (i : Fin m) :
    a.bit (displace x₁ k) i.val = a.upper.mask k i.val := by
  have h : k < x₁.total := by rw [v.files.total];omega
  simp only [Raw.bit,v.route,Layout.high,v.files.origin_at h,v.files.sizes,decide_eq_true b,ite_true]

theorem System.leg (b : t ∈ Agenda.packet γ base g₁) : t < ω.1 :=
  (mem_packet.mp b).2.trans_lt (v.files.ends g₁).1

theorem System.base_at (b : t ∈ Agenda.packet γ base g₁) (i : Fin m) :
    a.bit (displace x₁ (κ.1+t)) i.val = a.lower.mask t (e i).val := by
  have h : κ.1+t < x₁.total := by rw [v.files.total];exact Nat.add_lt_add_left (v.leg b) _
  simp [Raw.bit,v.route,Layout.high,Layout.lowIndex,v.files.origin_at h,v.files.sizes,v.link]

theorem System.base_inside (b : t ∈ Agenda.packet γ base g₁) :
    Group m (a.bit (displace x₁ (κ.1+t))) ⊆ e ⁻¹' B.area g₁ := by
  intro i h
  change a.bit _ _ = true at h
  rw [v.base_at b] at h
  obtain ⟨y,u⟩ := mem_packet.mp b
  rcases lt_or_eq_of_le u with f|rfl
  · exact v.member y f h
  rw [Strip.mask,v.lower.flags] at h
  exact (v.tail g₁ (e i)).mp h

end

/-! A lower group meeting an upper group is included in it and occurs earlier in the merged order. -/
section

include v

theorem System.site (b : k < κ.1) {i j : Fin m}
    (h : e i ∈ B.area g₁) (q : e j ∈ B.area g₁) :
    a.bit (displace x₁ k) i.val = a.bit (displace x₁ k) j.val := by
  obtain ⟨_,_,w,y⟩ := v.sync.hit g₁
  rw [v.top b,v.top b,Strip.mask,v.upper.flags]
  apply Bool.eq_iff_iff.mpr
  rw [v.length] at b
  exact same_site v.high w (Nat.zero_le _) (by simpa using b)
    ((y.zone _).mp h) ((y.zone _).mp q)

theorem System.cross (b : t ∈ Agenda.packet γ base g₁) (u : k < κ.1) {i : Fin m}
    (h : a.bit (displace x₁ (κ.1+t)) i.val = true)
    (w : a.bit (displace x₁ k) i.val = true) :
    displace x₁ (κ.1+t) < displace x₁ k ∧
      Group m (a.bit (displace x₁ (κ.1+t))) ⊆ Group m (a.bit (displace x₁ k)) := by
  have s : e i ∈ B.area g₁ := v.base_inside b h
  have q := (v.site u ((v.axis g₁) ▸ B.mem g₁) s).trans w
  rw [v.top u,Strip.mask,v.upper.flags] at q
  constructor
  · have f := (v.files.first g₁).2.2 k u q
    rw [v.files.above u,v.files.below b]
    refine lt_of_lt_of_le ?_ ((Agenda.strict γ _).monotone f)
    refine lt_of_lt_of_le ?_ (segment_tail γ _ B.rank g₁)
    exact Nat.add_lt_add_left (by
      obtain ⟨a₁,a₂⟩ := mem_packet.mp b
      unfold Columns.size
      omega) _
  intro j z
  exact (v.site u (v.base_inside b z) s).trans w

end

/-! Postorder is retained after substituting an entire block of lower requests for each virtual leaf. -/
section

include v

theorem System.ordered (h : o ≤ k) (j : k < a.count) {i z : Fin m}
    (p : a.bit o i.val = true) (q : a.bit k i.val = true) (w : a.bit o z.val = true) :
    a.bit k z.val = true := by
  rcases v.cases_slot (h.trans_lt j) with ⟨u,b,rfl⟩|⟨g,u,b,rfl⟩ <;>
    rcases v.cases_slot j with ⟨t,c,rfl⟩|⟨d,t,c,rfl⟩
  · rw [v.files.above b,v.files.above c] at h
    rw [v.top b] at p w
    rw [v.top c] at q ⊢
    exact v.mapped.nest u t ((Agenda.strict γ _).le_iff_le.mp h)
      (v.upper.count.symm ▸ c) _ i.isLt p q _ z.isLt w
  · exact False.elim (not_lt_of_ge h (v.cross c b q p).1)
  · exact (v.cross b c p q).2 w
  have gd : g = d := by
    by_contra y
    exact Set.disjoint_left.mp (B.apart g d y) (v.base_inside b p) (v.base_inside c q)
  subst d
  rw [v.files.below b,v.files.below c] at h
  rw [v.base_at b] at p w
  rw [v.base_at c] at q ⊢
  have f := (mem_packet.mp b).1
  have a₁ := (mem_packet.mp c).1
  exact v.inside.low.nest u t (by omega) (v.lower.count.symm ▸ v.leg c)
    _ (e i).isLt p q _ (e z).isLt w

end

/-! Every site in the combined order has a surviving active coordinate. -/
section

include v

omit v in
theorem contains_key (c : Pack.Checked n ω) (h : t < ω.1) :
    ∃ i : Fin n, (ω.2.1.2 t).1 = i.val ∧ (ω.2.1.2 t).2.2.2.2 i.val = true := by
  obtain ⟨i,z,u⟩ := c.unit h
  exact ⟨i,z,Classical.byContradiction fun g => one_ne_zero (u.symm.trans (c.small h i g))⟩

theorem System.live (u : Pack.Checked m κ) (l : Pack.Checked n ω) (h : o < a.count) :
    ∃ i : Fin m, a.bit o i.val = true := by
  rcases v.cases_slot h with ⟨k,c,rfl⟩|⟨g,t,c,rfl⟩
  · obtain ⟨i,_,s⟩ := contains_key u c
    exact ⟨i,by rw [v.top c,Strip.mask,v.upper.flags];exact s⟩
  obtain ⟨j,_,s⟩ := contains_key l (v.leg c)
  obtain ⟨f,b⟩ := mem_packet.mp c
  have y : j ∈ B.area g := by
    rcases lt_or_eq_of_le b with q|rfl
    · exact v.depth g _ f q s
    exact (v.tail g j).mp s
  obtain ⟨i,rfl⟩ := v.reach g y
  exact ⟨i,by rw [v.base_at c,Strip.mask,v.lower.flags];exact s⟩

end

/-! Support order on the actual last masks used by the odd kernel solver. -/
section

include v

structure ReadyRows (m b : ℕ) (x : Grid Bool) : Prop where
  has : ∀ k < b, ∃ i : Fin m, x k i.val = true
  nest : ∀ k j, k ≤ j → j < b → ∀ i z : Fin m, x k i.val = true → x j i.val = true →
    x k z.val = true → x j z.val = true

def endings (d : Table) (x : Grid Bool) := tab (fun _ => false) d.1 (fun k => x (tip d k))

theorem System.ends_ready (u : Pack.Checked m κ) (l : Pack.Checked n ω) :
    ReadyRows m a.plan.1 (endings a.plan (masks (sheet a a.plan))) := by
  have h := v.inside.sorted.blocks
  have b (k : ℕ) (w : k < a.plan.1) (i : Fin m) :
      endings a.plan (masks (sheet a a.plan)) k i.val = a.bit (tip a.plan k) i.val := by
    rw [endings,tab_in _ _ w,v.inside.read (h.room w) (v.width ▸ i.isLt)]
  constructor
  · intro k g
    obtain ⟨i,p⟩ := v.live u l (h.room g)
    exact ⟨i,(b k g i).trans p⟩
  intro k j z f i t p q w
  rw [b _ (z.trans_lt f)] at p w
  rw [b _ f] at q ⊢
  exact v.ordered (Nat.sub_le_sub_right (h.mono (Nat.succ_le_succ z) f) _) (h.room f) p q w

end

end

/-! Construct a well-formed Grove using the first active axis in each row. -/
section
open Nested
variable {z₀ : Grid Bool} {h : Mem Bool} {z₁ : Grove}

def firstTrue (m : ℕ) (f : Mem Bool) := (enumerate f m).2 0
def organize (b m : ℕ) (z₀ : Grid Bool) (h : Mem Bool) : Grove :=
  ((b,m),tab 0 b (fun k => firstTrue m (z₀ k)),z₀,h)

theorem ReadyRows.sound (q : ReadyRows m b z₀) (h : Mem Bool) :
    (organize b m z₀ h).Sound := by
  let y := organize b m z₀ h
  have u (k i : ℕ) : i ∈ y.area k ↔ i < m ∧ z₀ k i = true := by
    simp only [Grove.area,mem_filter,mem_range]
    rfl
  constructor
  · intro k p
    rw [u]
    obtain ⟨j,g⟩ := q.has k p
    have t := enumerate_spec (z₀ k) m
    obtain ⟨l,r,_⟩ := t.all _ j.isLt g
    change k < b at p
    change (tab 0 b (fun i => firstTrue m (z₀ i)) k < m ∧ z₀ k (tab 0 b (fun i => firstTrue m (z₀ i)) k) = true)
    rw [tab_in _ _ p]
    exact t.valid _ (Nat.zero_lt_of_lt r)
  intro k j l f
  by_cases w : Disjoint (y.area k) (y.area j)
  · exact .inr w
  obtain ⟨i,o,t⟩ := not_disjoint_iff.mp w
  obtain ⟨a,s⟩ := (u _ _).mp o
  refine .inl (fun i₀ b => (u _ _).mpr ?_)
  obtain ⟨a₀,s₀⟩ := (u _ _).mp b
  exact ⟨a₀,q.nest _ _ l f ⟨i,a⟩ ⟨i₀,a₀⟩ s ((u _ _).mp t).2 s₀⟩

/-! Pull the rows back along any address map that reaches all current axes. Out-of-range images are inactive. -/
def reused (n m b : ℕ) (f : Mem ℕ) (z₀ : Grid Bool) :=
  tab (fun _ => false) b (fun k => tab false n (fun i => decide (f i < m) && z₀ k (f i)))

theorem reused_in (z₀ : Grid Bool) (u : k < b) (y : i < n) :
    reused n m b f z₀ k i = true ↔ f i < m ∧ z₀ k (f i) = true := by
  simp [reused,tab_in _ _ u,tab_in _ _ y]

theorem ReadyRows.reuse (q : ReadyRows m b z₀)
    (w : ∀ i : Fin m, ∃ j < n, f j = i.val) :
    ReadyRows n b (reused n m b f z₀) := by
  constructor
  · intro k u
    obtain ⟨i,p⟩ := q.has k u
    obtain ⟨j,c,d⟩ := w i
    exact ⟨⟨j,c⟩,(reused_in _ u c).mpr (by rw [d];exact ⟨i.isLt,p⟩)⟩
  intro k j y u i l a t b₀
  have g := y.trans_lt u
  rw [reused_in _ g i.isLt] at a
  rw [reused_in _ u i.isLt] at t
  rw [reused_in _ g l.isLt] at b₀
  exact (reused_in _ u l.isLt).mpr ⟨b₀.1,
    q.nest _ _ y u ⟨_,a.1⟩ ⟨_,b₀.1⟩ a.2 t.2 b₀.2⟩

end

end NR53.Wedge.Spin.Deferred.Ledger.Masks
