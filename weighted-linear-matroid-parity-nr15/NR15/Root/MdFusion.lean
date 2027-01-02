import NR15.Root.MdPalette
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Ledger.Masks.Palette
open Finset Matrix Skew Postorder.Split Contacts.Remap.Runs
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n m k b t j o q i : ℕ} {p r : Mem Bool} {X Y : Type} {ι : Type*} {T U : ι → ℝ} {w : Ids}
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


def palette (m : ℕ) (r : Mem Bool) : Fin m → ℤ := Branched.signs (fun i => r i.val)
def colorAt (r : Mem Bool) (i : ℕ) : ℤ := if r i then 1 else -1
def agreement (j : Notice F) (r p : Mem Bool) (o : ℕ) : ℤ :=
  if j.raw.route.high o then colorAt r (j.raw.upper.key (j.raw.route.origin o))
  else if j.root o then -(if j.desk.bit (j.desk.now (j.boss o)) then 1 else -1)
  else colorAt p (j.raw.lower.key (j.raw.route.lowIndex o)) - j.removed o (colorAt p)

theorem keyed (v : Layers μ n r) (h : Adjacent μ o) :
    (Group n (μ.mask o)).Nonempty := by
  obtain ⟨i,u,_,y⟩ := v.active o h.next h.free
  exact ⟨⟨i,u⟩,y⟩

theorem wide_here (v : Layers μ n r) (h : Adjacent μ o)
    (p₀ : Pegged μ ω) (q : Branched.Reduce.Peel.Wide n ω) :
    2 < (Group n (μ.mask o)).ncard :=
  size_of_pair (e:=Function.Embedding.refl _) (wide_of p₀ q (Nat.lt_of_succ_lt h.next))
    (keyed v h) (fun i _ => ⟨i,rfl⟩)
section
open Branched

theorem upper_pair (h : Adjacent μ o) (c₀ : Layers μ m r)
    (v : Pegged μ κ) (q : Reduce.Peel.Wide m κ) (u : Monitors μ j₁)
    (p : Columns.Carries (orderTag m κ) 0 x₀) (d : κ.1 = x₀.nodes)
    (s : Synced e B D x₀ ρ π₁ (palette m r)) (l : ∀ g, B.axis g = e (j₁ g))
    (off : ∀ i ∉ x₀.hidden, χ i = palette m r i)
    (grade : ∀ j < μ.count, g₀ (idx j) = if r (μ.key j) then 1 else -1)
    (z : idx (o+1) = idx o + 1) :
    GoodPair χ g₀ (idx o) (μ.mask o) (μ.mask (o+1)) := by
  refine ⟨wide_here c₀ h v q,?_,?_⟩
  · rw [← z,grade o (Nat.lt_of_succ_lt h.next),grade _ h.next,c₀.eqKey _ h.next h.free]
  intro i b a
  by_cases hh : i ∈ x₀.hidden
  · exact (hidden_adjacent h v u p d s l hh).trans b
  rw [off _ hh] at a
  have w : r i.val = true := by
    by_contra y
    simp [palette,Branched.signs,y] at a
  exact c₀.row _ h.next h.free _ i.isLt w b

/-! A lower interval keeps its active rows and its target grade because the actual replay mask is monitored. -/
theorem lower_pair (h : Adjacent μ o) (c₀ : Layers μ n r)
    (v : Pegged μ ω) (q : Reduce.Peel.Wide n ω)
    (z : idx (o+1) = idx o + 1) (eg : ∀ i : Fin m, u i.val = (e i).val)
    (w : ∀ i ∈ Δ, Watch μ (e i).val)
    (scope : Group n (μ.mask o) ⊆ Set.range e)
    (off : ∀ i : Fin m, μ.mask (o+1) (e i).val = true →
      i ∉ Δ → χ i = 1 → r (e i).val = true)
    (grade : ∀ j, o ≤ j → j ≤ o+1 → ∀ Z : List (Fin m), Z.Nodup →
      Exactly Δ (Group m (μ.mask j ∘ u)) Z →
      g₀ (idx j) = (if r (μ.key j) then 1 else -1) - weight (ξ ∘ e) Z) :
    GoodPair χ g₀ (idx o) (μ.mask o ∘ u) (μ.mask (o+1) ∘ u) := by
  refine ⟨?_,?_,?_⟩
  · rw [map_group eg]
    exact size_of_pair (wide_of v q (Nat.lt_of_succ_lt h.next)) (keyed c₀ h) scope
  · obtain ⟨Z,n,x,y⟩ := h.group eg w
    rw [← z,grade o le_rfl (Nat.le_succ _) Z n x,grade _ (Nat.le_succ _) le_rfl Z n y,c₀.eqKey _ h.next h.free]
  intro i b a
  simp only [Function.comp_apply,eg] at b ⊢
  by_cases em : i ∈ Δ
  · exact (h.mark (w _ em)).trans b
  exact c₀.row _ h.next h.free _ (e i).isLt (off i b em a) b

end

/-! The same merged addresses drive the mathematical replay and the block tests. -/
section
variable {γ : V → Spin.Structure (Fin n)} {base : V → ℕ}
  {x₁ : Agenda.Files} {W : V → ℤ}


def LowSlots (a : Raw) (B : Base V n) (γ : V → Spin.Structure (Fin n))
    (base : V → ℕ) (e : Fin m ↪ Fin n) (Δ : Set (Fin m)) (g₀ : Mem ℤ) (r : Mem Bool) :=
  ∀ g, ∀ j, base g ≤ j → j < base g+(γ g).nodes → ∀ Z : List (Fin m), Z.Nodup →
    Exactly Δ (Group m (a.lower.mask j ∘ a.old)) Z →
      g₀ (a.lo j) = (if r (a.lower.key j) then 1 else -1) - weight (B.side ∘ e) Z

/-! The two run directories refer to the same current and initial coordinate systems. -/
section

structure MapSpec (a : Raw) (r p : Mem Bool) (e : Fin m ↪ Fin n)
    (B : Base V n) (j₁ : V → Fin m) (γ : V → Spin.Structure (Fin n))
    (base : V → ℕ) (κ ω : Replace.Packet F) (Δ : Set (Fin m)) : Prop where
  width : m = a.span
  inside : Fusion a n r p
  link : ∀ i : Fin m, a.old i.val = (e i).val
  upper : Pegged a.upper κ
  lower : Pegged a.lower ω
  upper_wide : Branched.Reduce.Peel.Wide m κ
  lower_wide : Branched.Reduce.Peel.Wide n ω
  reach : ∀ g, B.area g ⊆ Set.range e
  side : B.side = palette n p
  monitor : Monitors a.upper j₁
  watch : ∀ i ∈ Δ, Watch a.lower (e i).val
  depth : Depth ω B γ base
  strict : ∀ o, Adjacent a.lower o → ∃ g, base g ≤ o ∧ o+1 < base g+(γ g).nodes

variable (v : MapSpec a r p e B j₁ γ base κ ω Δ)
include v
theorem MapSpec.mapped : Layers a.upper m r := v.width.symm ▸ v.inside.high

theorem MapSpec.member {g : V} (y : base g ≤ o) (t : o < base g+(γ g).nodes) :
    Group n (a.lower.mask o) ⊆ B.area g := by
  rw [Strip.mask,v.lower.flags]
  exact v.depth g o y t

end

/-! All adjacent-pivot requirements are derived from the actual mask, both archive positions, and the two grade formulas. -/
section
open Branched

theorem MapSpec.regular (v : MapSpec a r p e B j₁ γ base κ ω Δ)
    (q : s.1 = sheet a a.plan)
    (w : Columns.Carries (orderTag m κ) 0 x₀) (d : κ.1 = x₀.nodes)
    (y : Synced e B D x₀ ρ π₁ (palette m r))
    (l : ∀ g, B.axis g = e (j₁ g))
    (off : ∀ i ∉ x₀.hidden, i ∉ Δ)
    (mask : ∀ i, i ∈ Z ↔ i ∈ Δ)
    (u : ∀ j < a.upper.count, g₀ (a.route.dest j) = if r (a.upper.key j) then 1 else -1)
    (h : LowSlots a B γ base e Δ g₀ p) :
    s.Regular (twist Z (blend e x₀ B.side (palette m r))) g₀ := by
  apply v.inside.regular v.width q
  constructor
  · intro o t b
    exact upper_pair ⟨t,b⟩ v.mapped v.upper v.upper_wide v.monitor w d y l
      (fun i m => by rw [twist,ite_eq_right (mt (mask i).mp (off i m)),blend_ordinary m])
      u (v.inside.move_high ⟨t,b⟩)
  intro o t b
  obtain ⟨g,y₀,t₀⟩ := v.strict o ⟨t,b⟩
  refine lower_pair (ξ:=B.side) ⟨t,b⟩ v.inside.low v.lower v.lower_wide
    (v.inside.move_low ⟨t,b⟩) v.link v.watch ((v.member y₀ (Nat.lt_of_succ_lt t₀)).trans
      (v.reach g)) ?_ (fun j l u => h g j (y₀.trans l) (u.trans_lt t₀))
  intro i m n z
  have a : i ∈ x₀.hidden := (y.hidden i).mpr ⟨g,v.member (Nat.le_succ_of_le y₀) t₀ m⟩
  rw [twist,ite_eq_right (mt (mask i).mp n),blend_hidden a,v.side] at z
  by_contra d
  simp [palette,Branched.signs,d] at z

end

/-! Consistent coordinates for the interleaved upper and lower branch requests. -/
section
variable {g₁ g₂ : V} {h₁ : ℕ}

structure Draft (a : Raw) (x₁ : Agenda.Files) (r p : Mem Bool) (e : Fin m ↪ Fin n)
    (B : Base V n) (j₁ : V → Fin m) (γ : V → Spin.Structure (Fin n))
    (base : V → ℕ) (κ ω : Replace.Packet F) (Δ : Set (Fin m))
    (x₀ : Upper (Fin m)) (D : V → Act F n) (ρ : Fin m → Fin m) (π₁ : Fin m → ℤ) : Prop
    extends MapSpec a r p e B j₁ γ base κ ω Δ where
  route : a.route = Agenda.layout x₁
  files : Source x₁ B γ j₁ κ ω base
  tail : ∀ g i, (Branched.orderTag n ω).zone (base g+(γ g).nodes) i ↔ i ∈ B.area g
  sync : Synced e B D x₀ ρ π₁ (palette m r)
  axis : ∀ g, B.axis g = e (j₁ g)
  high : Columns.Carries (Branched.orderTag m κ) 0 x₀
  length : κ.1 = x₀.nodes

variable (v : Draft a x₁ r p e B j₁ γ base κ ω Δ x₀ D ρ π₁)
include v
theorem Draft.total : a.count = x₁.total := by
  rw [Raw.count,v.route]
  rfl

theorem Draft.cases_slot (h : o < a.count) :
    (∃ k < κ.1, o = displace x₁ k) ∨
      (∃ g t, t ∈ Agenda.packet γ base g ∧ o = displace x₁ (κ.1+t)) := by
  rw [v.total] at h
  obtain ⟨k,b,rfl⟩ := v.files.onto h
  by_cases u : k < κ.1
  · exact .inl ⟨k,u,rfl⟩
  rw [v.files.total] at b
  have z : k-κ.1 < ω.1 := by omega
  obtain ⟨g,c⟩ := v.files.seen _ z
  exact .inr ⟨g,k-κ.1,mem_packet.mpr (((v.files.ends g).2 _ z).mp c),by rw [Nat.add_sub_of_le (not_lt.mp u)]⟩

end

end

end NR53.Wedge.Spin.Deferred.Ledger.Masks.Palette

namespace NR53.Wedge.Spin.Deferred.Ledger.Masks.Palette
open Finset Matrix Skew Postorder.Split Contacts.Remap.Runs
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n m k b t j o q i : ℕ} {p r : Mem Bool} {X Y : Type} {ι : Type*} {T U : ι → ℝ} {w : Ids}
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
variable (v : Draft a x₁ r p e B j₁ γ base κ ω Δ x₀ D ρ π₁)

section

include v

theorem Draft.top (b : k < κ.1) (i : Fin m) :
    a.bit (displace x₁ k) i.val = a.upper.mask k i.val := by
  have h : k < x₁.total := by rw [v.files.total];omega
  simp only [Raw.bit,v.route,Layout.high,v.files.origin_at h,v.files.sizes,decide_eq_true b,ite_true]

theorem Draft.leg (b : t ∈ Agenda.packet γ base g₁) : t < ω.1 :=
  (mem_packet.mp b).2.trans_lt (v.files.ends g₁).1

theorem Draft.base_at (b : t ∈ Agenda.packet γ base g₁) (i : Fin m) :
    a.bit (displace x₁ (κ.1+t)) i.val = a.lower.mask t (e i).val := by
  have h : κ.1+t < x₁.total := by rw [v.files.total];exact Nat.add_lt_add_left (v.leg b) _
  simp [Raw.bit,v.route,Layout.high,Layout.lowIndex,v.files.origin_at h,v.files.sizes,v.link]

theorem Draft.base_inside (b : t ∈ Agenda.packet γ base g₁) :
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

theorem Draft.site (b : k < κ.1) {i j : Fin m}
    (h : e i ∈ B.area g₁) (q : e j ∈ B.area g₁) :
    a.bit (displace x₁ k) i.val = a.bit (displace x₁ k) j.val := by
  obtain ⟨_,_,w,y⟩ := v.sync.hit g₁
  rw [v.top b,v.top b,Strip.mask,v.upper.flags]
  apply Bool.eq_iff_iff.mpr
  rw [v.length] at b
  exact same_site v.high w (Nat.zero_le _) (by simpa using b)
    ((y.zone _).mp h) ((y.zone _).mp q)

theorem Draft.cross (b : t ∈ Agenda.packet γ base g₁) (u : k < κ.1) {i : Fin m}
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

theorem Draft.ordered (h : o ≤ k) (j : k < a.count) {i z : Fin m}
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

theorem Draft.live (u : Pack.Checked m κ) (l : Pack.Checked n ω) (h : o < a.count) :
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

theorem Draft.ends_ready (u : Pack.Checked m κ) (l : Pack.Checked n ω) :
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

end NR53.Wedge.Spin.Deferred.Ledger.Masks.Palette

namespace NR53.Wedge.Spin.Deferred.Ledger.Masks.Palette
open Finset Matrix Skew Postorder.Split Contacts.Remap.Runs
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n m k b t j o q i : ℕ} {p r : Mem Bool} {X Y : Type} {ι : Type*} {T U : ι → ℝ} {w : Ids}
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
open Nested
variable {z₀ : Grid Bool} {h : Mem Bool} {z₁ : Grove}

section

theorem Draft.masks_ready (v : Draft a x₁ r p e B j₁ γ base κ ω Δ x₀ D ρ π₁)
    (u : Pack.Checked m κ) (l : Pack.Checked n ω) :
    ReadyRows m a.count (masks (sheet a a.plan)) := by
  constructor
  · intro k c
    obtain ⟨i,y⟩ := v.live u l c
    exact ⟨i,(v.inside.read c (v.width ▸ i.isLt)).trans y⟩
  intro k j b s i t c d f
  rw [v.inside.read (b.trans_lt s) (v.width ▸ i.isLt)] at c
  rw [v.inside.read s (v.width ▸ i.isLt)] at d
  rw [v.inside.read (b.trans_lt s) (v.width ▸ t.isLt)] at f
  rw [v.inside.read s (v.width ▸ t.isLt)]
  exact v.ordered b s c d f

end

/-! Both the contact-form and the ordinary-form calls accept the same combined support table. -/
section
variable {c₀ c₁ : Call F} {ε : Fin m ↪ Fin t}

theorem Draft.prepare (v : Draft a x₁ r p e B j₁ γ base κ ω Δ x₀ D ρ π₁)
    (u : Pack.Checked m κ) (l : Pack.Checked n ω) (b : c₀.Accurate ε)
    (x : Grid F) :
    (c₀.extend (sheet a a.plan) x).Ready ε := by
  exact ⟨v.inside.sorted.blocks,⟨v.width.symm,b.size_eq,b.forward,b.backwards,v.ends_ready u l⟩,
    ⟨v.width.symm,b.size_eq,b.forward,b.backwards,v.masks_ready u l⟩,
    rfl,fun _ h => tab_in (fun _ => false) (fun k => masks (sheet a a.plan) (tip a.plan k)) h,rfl,rfl,rfl⟩

end
end NR53.Wedge.Spin.Deferred.Ledger.Masks.Palette
