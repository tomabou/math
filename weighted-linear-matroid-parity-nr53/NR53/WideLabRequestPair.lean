import NR53.WideLabRequestImages

/-! An odd-kernel assay reads a vector on the solver's coordinates and restricts it to the selected group in current coordinates. -/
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
open Nested
variable {z₀ : Grid Bool} {h : Mem Bool} {z₁ : Grove}

section

abbrev Assay (F : Type) :=
  (ℕ × ℕ × ℕ) × (Grid Bool × Mem ℕ × Mem ℕ) × Mem Bool × Grid F × Grid F

namespace Assay
variable (u : Assay F)
abbrev count := u.1.1
abbrev width := u.1.2.1
abbrev size := u.1.2.2
abbrev zone := u.2.1.1
abbrev src := u.2.1.2.1
abbrev dst := u.2.1.2.2
abbrev chosen := u.2.2.1
abbrev coeff := u.2.2.2.1
abbrev probe := u.2.2.2.2
def land := reused u.size u.width u.count u.src u.zone
def batch := organize u.count u.size u.land u.chosen
def query : Grove.Request F := (u.batch,u.coeff,u.probe)
def restrict (z : Grid F) :=
  tab (fun _ => 0) u.count (fun k => tab 0 u.width (fun i =>
    if u.zone k i then z k (u.dst i) else 0))
def result := u.restrict (u.batch.answers u.coeff u.probe)

structure Ready (e : Fin m ↪ Fin n) : Prop where
  current : u.width = m
  extended : u.size = n
  forward : ∀ i, u.dst i.val = (e i).val
  backwards : ∀ i, u.src (e i).val = i.val
  ordered : ReadyRows m u.count u.zone

variable {u}
theorem Ready.sound (b : u.Ready e) : u.batch.Sound := by
  apply ReadyRows.sound
  apply ReadyRows.reuse
  · rw [b.current]
    exact b.ordered
  rw [b.current]
  exact fun i => ⟨(e i).val,by rw [b.extended];exact (e i).isLt,b.backwards i⟩

theorem Ready.read (b : u.Ready e) (s : k < u.count) (i : Fin m) :
    u.result k i.val =
      if u.zone k i.val then u.batch.answers u.coeff u.probe k (e i).val else 0 := by
  rw [result,restrict,tab_in _ _ s,tab_in _ _ (show i.val < u.width by rw [b.current];exact i.isLt),
    b.forward]

end Assay

end

/-! A single invocation works simultaneously for every list order producing the same chosen mask. -/
section
variable {u₀ u₁ : Assay F} {Λ : Set (Fin m)} {Z₁ : List (Fin n)}
  {A₁ : Form F (Fin n → F)} {f₁ : Module.Dual F (Fin n → F)}

def Responds (e : Fin m ↪ Fin n) (Λ : Set (Fin m)) (A₁ : Form F (Fin n → F))
    (Z₁ : List (Fin n)) (f₁ : Module.Dual F (Fin n → F)) (v : Fin m → F) :=
  ∀ y, KernelLine (oddMatrix A₁ Z₁ f₁) y →
    ∃ z, oddMatrix A₁ Z₁ f₁ *ᵥ z = 0 ∧ z ≠ 0 ∧
      ∀ i, v i = if i ∈ Λ then raised A₁ Z₁ f₁ z (e i) else 0

theorem Assay.Ready.response (b : u₀.Ready e) (s : k < u₀.count)
    (z : ∀ i : Fin m, u₀.zone k i.val = true ↔ i ∈ Λ)
    (h : ∀ i : Fin n, i ∈ Z₁ ↔ u₀.chosen i.val = true ∧
      u₀.src i.val < m ∧ u₀.zone k (u₀.src i.val) = true)
    (c : ∀ i ∈ Z₁, ∀ j : Fin n, u₀.coeff i.val j.val = physical A₁ i j)
    (d : ∀ i : Fin n, u₀.probe k i.val = f₁ (axis F i)) :
    Responds e Λ A₁ Z₁ f₁ (fun i => u₀.result k i.val) := by
  intro y t
  have h₁ : ∀ i : Fin n, i ∈ Z₁ ↔ (u₀.chosen i.val && u₀.land k i.val) = true := by
    intro i
    rw [Bool.and_eq_true,Assay.land,reused_in _ s (b.extended.symm ▸ i.isLt),b.current]
    exact h i
  obtain ⟨r,l,w,p⟩ := b.sound.response (e:=finCongr b.extended.symm)
    (C:=u₀.coeff) (G:=u₀.probe) s h₁ c d t.kill t.ne
  refine ⟨r,l,w,fun i => ?_⟩
  change u₀.result k i.val = _
  rw [b.read s]
  exact if_congr (z i) (p (e i)) rfl

/-! Logical extensions of the paid answers. Only the endpoint assay must be executed. -/
section

abbrev Extension (F : Type) := Table × Assay F × Assay F

namespace Extension
variable (w : Extension F)
abbrev cuts := w.1
abbrev full := w.2.1
abbrev paid := w.2.2

def read (o : ℕ) : Mem F :=
  if v : ∃ k < w.cuts.1, tip w.cuts k = o then w.paid.result v.choose
  else w.full.result o

variable {w}
theorem end_at (h : Blocks w.full.count (fun _ => 0) w.cuts)
    (b : k < w.cuts.1) : w.read (tip w.cuts k) = w.paid.result k := by
  have p : ∃ j < w.cuts.1, tip w.cuts j = tip w.cuts k := ⟨k,b,rfl⟩
  have v : p.choose = k := by
    obtain ⟨f,c⟩ := p.choose_spec
    refine same_block h f b (h.lower f) (by rw [← h.next f];omega)
      (by rw [c];exact h.lower b) ?_
    rw [c,← h.next b]
    omega
  rw [read,dite_eq_left p,v]

structure Ready (w : Extension F) (e : Fin m ↪ Fin n) : Prop where
  blocks : Blocks w.full.count (fun _ => 0) w.cuts
  actual : w.paid.Ready e
  logical : w.full.Ready e
  records : w.paid.count = w.cuts.1
  zones : ∀ k < w.cuts.1, w.paid.zone k = w.full.zone (tip w.cuts k)
  same : w.paid.src = w.full.src
  shared : w.paid.chosen = w.full.chosen
  cells : w.paid.coeff = w.full.coeff

end Extension

end

/-! Provable answers at every logical slot, with the actual paid answer at the end of each interval. -/
section
variable {v₀ v₁ : Extension F}

def Extension.Knows (v₀ : Extension F) (o : ℕ) (f : Module.Dual F (Fin n → F)) :=
  (∀ i : Fin n, v₀.full.probe o i.val = f (axis F i)) ∧
    ∀ k < v₀.cuts.1, tip v₀.cuts k = o → ∀ i : Fin n, v₀.paid.probe k i.val = f (axis F i)

theorem Extension.Ready.response (b : v₀.Ready e) (s : o < v₀.full.count)
    (z : ∀ i : Fin m, v₀.full.zone o i.val = true ↔ i ∈ Λ)
    (h : ∀ i : Fin n, i ∈ Z₁ ↔ v₀.full.chosen i.val = true ∧
      v₀.full.src i.val < m ∧ v₀.full.zone o (v₀.full.src i.val) = true)
    (c : ∀ i ∈ Z₁, ∀ j : Fin n, v₀.full.coeff i.val j.val = physical A₁ i j)
    (d : v₀.Knows o f₁) :
    Responds e Λ A₁ Z₁ f₁ (fun i => v₀.read o i.val) := by
  by_cases q : ∃ k < v₀.cuts.1, tip v₀.cuts k = o
  · obtain ⟨k,r,rfl⟩ := q
    rw [Extension.end_at b.blocks r]
    refine b.actual.response (b.records.symm ▸ r) ?_ ?_ ?_ (d.2 _ r rfl)
    · rw [b.zones k r]
      exact z
    · rw [b.same,b.shared,b.zones k r]
      exact h
    rw [b.cells]
    exact c
  rw [Extension.read,dite_eq_right q]
  exact b.logical.response s z h c d.1

/-! Choose between the contact-form solver and the initial-form solver at a single compressed record. -/
def mix (g : Mem Bool) (d : Table) (x y : Grid F) :=
  tab (fun _ => 0) d.1 (fun k => if g (tip d k) then x k else y k)

def mixed (g : Mem Bool) (v₀ v₁ : Extension F) (o : ℕ) :=
  if g o then v₀.read o else v₁.read o

theorem mix_match {n₁ : ℕ} {e₀ : Fin m ↪ Fin n₁} (g : Mem Bool)
    (hi : v₀.Ready e₀) (lo : v₁.Ready e)
    (up : v₀.cuts = s.cuts) (dw : v₁.cuts = s.cuts) :
    Script.Match s m (mixed g v₀ v₁) (mix g s.cuts v₀.paid.result v₁.paid.result) := by
  intro k b i
  have p := Extension.end_at hi.blocks (k:=k) (by rw [up];exact b)
  have q := Extension.end_at lo.blocks (k:=k) (by rw [dw];exact b)
  rw [up] at p
  rw [dw] at q
  rw [mix,tab_in _ _ b,mixed,p,q]

/-! A request consists of address maps, an active set, a sparse row matrix and the requested covectors. -/
section

abbrev Call (F : Type) := (ℕ × Mem ℕ × Mem ℕ) × Mem Bool × Grid F × Grid F

namespace Call
variable (c : Call F)
abbrev size := c.1.1
abbrev src := c.1.2.1
abbrev dst := c.1.2.2
abbrev chosen := c.2.1
abbrev coeff := c.2.2.1
abbrev probe := c.2.2.2

def assay (z : Sheet) : Assay F :=
  ((z.plan.1,z.span,c.size),(endings z.plan (masks z),c.src,c.dst),c.2)

def extend (z : Sheet) (x : Grid F) : Extension F :=
  (z.plan,((z.count,z.span,c.size),(masks z,c.src,c.dst),c.chosen,c.coeff,x),c.assay z)

structure Accurate (e : Fin m ↪ Fin n) : Prop where
  size_eq : c.size = n
  forward : ∀ i : Fin m, c.dst i.val = (e i).val
  backwards : ∀ i : Fin m, c.src (e i).val = i.val

end Call

theorem System.masks_ready (v : System a x₁ r p e B j₁ γ base κ ω Δ x₀ D ρ π₁)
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

theorem System.prepare (v : System a x₁ r p e B j₁ γ base κ ω Δ x₀ D ρ π₁)
    (u : Pack.Checked m κ) (l : Pack.Checked n ω) (b : c₀.Accurate ε)
    (x : Grid F) :
    (c₀.extend (sheet a a.plan) x).Ready ε := by
  exact ⟨v.inside.sorted.blocks,⟨v.width.symm,b.size_eq,b.forward,b.backwards,v.ends_ready u l⟩,
    ⟨v.width.symm,b.size_eq,b.forward,b.backwards,v.masks_ready u l⟩,
    rfl,fun _ h => tab_in (fun _ => false) (fun k => masks (sheet a a.plan) (tip a.plan k)) h,rfl,rfl,rfl⟩

def invoke (z : Sheet) (g : Mem Bool) (c₀ c₁ : Call F) :=
  mix g z.plan (c₀.assay z).result (c₁.assay z).result

def simulate (z : Sheet) (g : Mem Bool) (c₀ c₁ : Call F) (x y : Grid F) :=
  mixed g (c₀.extend z x) (c₁.extend z y)

theorem paired (hi : (c₀.extend s.1 x).Ready ε)
    (lo : (c₁.extend s.1 y).Ready (Function.Embedding.refl (Fin m))) (g : Mem Bool) :
    Script.Match s m (simulate s.1 g c₀ c₁ x y) (invoke s.1 g c₀ c₁) :=
  mix_match g hi lo rfl rfl

end

end

end

end NR53.Wedge.Spin.Deferred.Ledger.Masks
