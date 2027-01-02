import NR53.WideLabChainLevels
import NR53.WideLabChainMapped
import NR53.WideLabChainStrict

/-! A projected upper machine keeps its ordinary rows and guards every virtual row by a watched pivot. -/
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

section
open Branched

theorem upper_pair (h : Adjacent μ o) (c₀ : Strata μ m r)
    (v : Pegged μ κ) (q : Reduce.Peel.Wide m κ) (u : Monitors μ j₁)
    (p : Columns.Carries (orderTag m κ) 0 x₀) (d : κ.1 = x₀.nodes)
    (s : Synced e B D x₀ ρ π₁ (tones m r)) (l : ∀ g, B.axis g = e (j₁ g))
    (off : ∀ i ∉ x₀.hidden, χ i = tones m r i)
    (grade : ∀ j < μ.count, g₀ (idx j) = if μ.key j < r then 1 else -1)
    (z : idx (o+1) = idx o + 1) :
    GoodPair χ g₀ (idx o) (μ.mask o) (μ.mask (o+1)) := by
  refine ⟨wide_here c₀ h v q,?_,?_⟩
  · rw [← z,grade o (Nat.lt_of_succ_lt h.next),grade _ h.next,h.key c₀]
  intro i b a
  by_cases hh : i ∈ x₀.hidden
  · exact (hidden_adjacent h v u p d s l hh).trans b
  rw [off _ hh] at a
  have w : i.val < r := by
    by_contra y
    simp [tones,Branched.signs,rowBits,y] at a
  exact c₀.row _ h.next h.free _ w b

/-! A lower interval keeps its active rows and its target grade because the actual replay mask is monitored. -/
theorem lower_pair (h : Adjacent μ o) (c₀ : Strata μ n r)
    (v : Pegged μ ω) (q : Reduce.Peel.Wide n ω)
    (z : idx (o+1) = idx o + 1) (eg : ∀ i : Fin m, u i.val = (e i).val)
    (w : ∀ i ∈ Δ, Watch μ (e i).val)
    (scope : Group n (μ.mask o) ⊆ Set.range e)
    (off : ∀ i : Fin m, μ.mask (o+1) (e i).val = true →
      i ∉ Δ → χ i = 1 → (e i).val < r)
    (grade : ∀ j, o ≤ j → j ≤ o+1 → ∀ Z : List (Fin m), Z.Nodup →
      Exactly Δ (Group m (μ.mask j ∘ u)) Z →
      g₀ (idx j) = (if μ.key j < r then 1 else -1) - weight (ξ ∘ e) Z) :
    GoodPair χ g₀ (idx o) (μ.mask o ∘ u) (μ.mask (o+1) ∘ u) := by
  refine ⟨?_,?_,?_⟩
  · rw [map_group eg]
    exact size_of_pair (wide_of v q (Nat.lt_of_succ_lt h.next)) (keyed c₀ h) scope
  · obtain ⟨Z,n,x,y⟩ := h.group eg w
    rw [← z,grade o le_rfl (Nat.le_succ _) Z n x,grade _ (Nat.le_succ _) le_rfl Z n y,h.key c₀]
  intro i b a
  simp only [Function.comp_apply,eg] at b ⊢
  by_cases e : i ∈ Δ
  · exact (h.mark (w _ e)).trans b
  exact c₀.row _ h.next h.free _ (off i b e a) b

end

/-! The same merged addresses drive the mathematical replay and the block tests. -/
section
variable {γ : V → Spin.Structure (Fin n)} {base : V → ℕ}
  {x₁ : Agenda.Files} {W : V → ℤ}

def Raw.lo (a : Raw) (i : ℕ) := a.route.dest (a.upper.count+i)

theorem Within.move_high (v : Within a n r p) (h : Adjacent a.upper o) :
    a.route.dest (o+1) = a.route.dest o+1 :=
  (v.route.next o (by rw [v.route.length];have := h.next;omega)
    (by rw [priorBit,ite_eq_left (Nat.lt_of_succ_lt h.next)];exact h.openAt)).2

theorem Within.move_low (v : Within a n r p) (h : Adjacent a.lower o) :
    a.lo (o+1) = a.lo o+1 := by
  rw [Raw.lo,Raw.lo,← Nat.add_assoc]
  exact (v.route.next _ (by rw [v.route.length];exact Nat.add_lt_add_left (Nat.lt_of_succ_lt h.next) _)
    (by simp [priorBit,not_lt.mpr (Nat.le_add_right _ _),h.openAt])).2

def Depth (ω : Replace.Packet F) (B : Base V n) (γ : V → Spin.Structure (Fin n))
    (base : V → ℕ) :=
  ∀ g, ∀ t, base g ≤ t → t < base g+(γ g).nodes →
    Branched.Reduce.Peel.zone n ω t ⊆ B.area g

def OriginalSlots (a : Raw) (B : Base V n) (γ : V → Spin.Structure (Fin n))
    (base : V → ℕ) (e : Fin m ↪ Fin n) (Δ : Set (Fin m)) (g₀ : Mem ℤ) (r : ℕ) :=
  ∀ g, ∀ j, base g ≤ j → j < base g+(γ g).nodes → ∀ Z : List (Fin m), Z.Nodup →
    Exactly Δ (Group m (a.lower.mask j ∘ a.old)) Z →
      g₀ (a.lo j) = (if a.lower.key j < r then 1 else -1) - weight (B.side ∘ e) Z

/-! The two run directories refer to the same current and initial coordinate systems. -/
section

structure Binding (a : Raw) (r p : ℕ) (e : Fin m ↪ Fin n)
    (B : Base V n) (j₁ : V → Fin m) (γ : V → Spin.Structure (Fin n))
    (base : V → ℕ) (κ ω : Replace.Packet F) (Δ : Set (Fin m)) : Prop where
  width : m = a.span
  inside : Within a n r p
  link : ∀ i : Fin m, a.old i.val = (e i).val
  upper : Pegged a.upper κ
  lower : Pegged a.lower ω
  upper_wide : Branched.Reduce.Peel.Wide m κ
  lower_wide : Branched.Reduce.Peel.Wide n ω
  reach : ∀ g, B.area g ⊆ Set.range e
  side : B.side = Branched.tones n p
  monitor : Monitors a.upper j₁
  watch : ∀ i ∈ Δ, Watch a.lower (e i).val
  depth : Depth ω B γ base
  strict : ∀ o, Adjacent a.lower o → ∃ g, base g ≤ o ∧ o+1 < base g+(γ g).nodes

variable (v : Binding a r p e B j₁ γ base κ ω Δ)
include v
theorem Binding.mapped : Strata a.upper m r := v.width.symm ▸ v.inside.high

theorem Binding.member {g : V} (y : base g ≤ o) (t : o < base g+(γ g).nodes) :
    Group n (a.lower.mask o) ⊆ B.area g := by
  rw [Strip.mask,v.lower.flags]
  exact v.depth g o y t

end

/-! All adjacent-pivot requirements are derived from the actual mask, both archive positions, and the two grade formulas. -/
section
open Branched

theorem Binding.regular (v : Binding a r p e B j₁ γ base κ ω Δ)
    (q : s.1 = sheet a a.plan)
    (w : Columns.Carries (orderTag m κ) 0 x₀) (d : κ.1 = x₀.nodes)
    (y : Synced e B D x₀ ρ π₁ (tones m r))
    (l : ∀ g, B.axis g = e (j₁ g))
    (off : ∀ i ∉ x₀.hidden, i ∉ Δ)
    (mask : ∀ i, i ∈ Z ↔ i ∈ Δ)
    (u : ∀ j < a.upper.count, g₀ (a.route.dest j) = if a.upper.key j < r then 1 else -1)
    (h : OriginalSlots a B γ base e Δ g₀ p) :
    s.Regular (twist Z (blend e x₀ B.side (tones m r))) g₀ := by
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
  simp [tones,Branched.signs,rowBits,d] at z

end

/-! Consistent coordinates for the interleaved upper and lower branch requests. -/
section
variable {g₁ g₂ : V} {h₁ : ℕ}

structure System (a : Raw) (x₁ : Agenda.Files) (r p : ℕ) (e : Fin m ↪ Fin n)
    (B : Base V n) (j₁ : V → Fin m) (γ : V → Spin.Structure (Fin n))
    (base : V → ℕ) (κ ω : Replace.Packet F) (Δ : Set (Fin m))
    (x₀ : Upper (Fin m)) (D : V → Act F n) (ρ : Fin m → Fin m) (π₁ : Fin m → ℤ) : Prop
    extends Binding a r p e B j₁ γ base κ ω Δ where
  route : a.route = Agenda.layout x₁
  files : Source x₁ B γ j₁ κ ω base
  tail : ∀ g i, (Branched.orderTag n ω).zone (base g+(γ g).nodes) i ↔ i ∈ B.area g
  sync : Synced e B D x₀ ρ π₁ (Branched.tones m r)
  axis : ∀ g, B.axis g = e (j₁ g)
  high : Columns.Carries (Branched.orderTag m κ) 0 x₀
  length : κ.1 = x₀.nodes

variable (v : System a x₁ r p e B j₁ γ base κ ω Δ x₀ D ρ π₁)
include v
theorem System.total : a.count = x₁.total := by
  rw [Raw.count,v.route]
  rfl

theorem System.cases_slot (h : o < a.count) :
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

end NR53.Wedge.Spin.Deferred.Ledger.Masks
