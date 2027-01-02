import NR53.WideLabLedgerLogCost
import NR53.WideLabUpperHidden

/-! Sum the costs using disjointness of the hidden domains. Historical pivot counts need not add up to the rank. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred
open Matrix Finset Module Skew
open scoped Classical
namespace Ledger
variable {F : Type} [Field F] [DecidableEq F]
  {n m : ℕ} {L S : Set (Fin n)} {p s : Fin n → ℤ} {a b i j : Fin n}
  {M : (Fin n → F) ≃ₗ[F] (Fin n → F)}
  {A Z : Form F (Fin n → F)} {G : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r t ℓ : ℕ} {l : ℤ} {u : Ids} {flags : Mem Bool}
  {Y X : Type} {J : Type*} {T : J → ℝ}
variable {d : Patch F} {z : Palette} {y : Leaf F} {p₀ : Mem ℤ}
open Branched
variable {α : Addresses} {e : Fin m ↪ Fin n} {f : Fin t ↪ Fin m} {σ : Fin m → Bool}
variable {o : Order F} {v : Log F} {w : J → Order F}
variable {V : Type} [Fintype V] {g : V} {b₀ : ℕ}
variable {B : Base V n} {D : V → Act F n} {k : ℕ}

def allowance (n k : ℕ) := (2*(n:ℝ)+1)*(2*(k:ℝ)+1)

theorem width_le (n k : ℕ) : (n:ℝ) ≤ allowance n k :=
  (show (n:ℝ) ≤ 2*(n:ℝ)+1 by linarith).trans
    (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_left (by positivity)))

theorem Stored.volume (u : Stored v e B D k) :
    ∑ g, ((v.leaf (B.axis g).val).1.1.N+1) ≤ 2*n := by
  have q (g) : (v.leaf (B.axis g).val).1.1.N = Fintype.card (↥(B.area g)) :=
    (u.localData g).matrix.cells.count
  simp_rw [q]
  rw [sum_add_distrib,sum_const,card_univ,smul_eq_mul,mul_one]
  have t := B.mass
  have y := B.bound
  omega

theorem Stored.total (u : Stored o.prior e B D k) :
    o.work ≤ allowance n k := by
  let c := fun i => labor (o.atLeaf i)
  let t := fun g => ((o.prior.leaf (B.axis g).val).1.1.N:ℝ)+1
  have eq : o.work = ∑ g, c (B.axis g).val := by
    obtain ⟨j,r⟩ := u.roots
    rw [Order.work,← Fin.sum_univ_eq_sum_range (fun i => c (o.prior.list.2 i)),
      ← Equiv.sum_comp j (fun g => c (B.axis g).val)]
    exact sum_congr rfl (fun i _ => congrArg c (r i).symm)
  have l : ∑ g, t g ≤ 2*(n:ℝ)+1 := by
    refine le_trans ?_ (le_add_of_nonneg_right zero_le_one)
    unfold t
    exact_mod_cast u.volume
  rw [eq,allowance]
  apply le_trans _ (mul_le_mul_of_nonneg_right l (by positivity))
  rw [sum_mul]
  refine sum_le_sum (fun g _ => mul_le_mul_of_nonneg_left ?_ (by positivity))
  have b := Nat.cast_le (α:=ℝ) |>.mpr (u.span g)
  have d := Nat.cast_le (α:=ℝ) |>.mpr u.cap
  change ((o.prior.leaf (B.axis g).val).1.1.width:ℝ) + o.prior.pigment.2.1 + 1 ≤ _
  linarith only [b,d]

theorem Stored.charges (u : Stored o.prior e B D k) (r : Assign o.1.2 f σ) :
    (o.prior.route.1:ℝ) ≤ allowance n k ∧
    (o.1.2.1.1:ℝ) ≤ allowance n k ∧ o.work ≤ allowance n k := by
  have b : t ≤ m := by simpa using Fintype.card_le_of_injective f f.injective
  have q : m ≤ n := by simpa using Fintype.card_le_of_injective e e.injective
  rw [u.link.size,r.size]
  exact ⟨width_le ..,(Nat.cast_le.mpr (b.trans q)).trans (width_le ..),u.total⟩

/-! The same contact event changes the full transformation, its equality component and the stored coefficients. -/
theorem Act.output {v : Act F n} (g : b ∈ L) (h : 0 < l)
    (u : Compact L v.touched p s a v.pin v.map v.form v.tight)
    (w : Legal (stretch (edge a b p) b l) (edge a b s) A)
    (y : ∀ i ∉ L, A.val (axis F i) = 0) :
    let v' := v.replace p a b A
    Compact L v'.touched p s a b v'.map v'.form v'.tight :=
  (Upper.turn_keeps u g).contact h w y

theorem Act.full (v : Act F n) (p : Fin n → ℤ) (a b : Fin n) (A : Form F (Fin n → F)) :
    (v.replace p a b A).op a = ((v.op a).trans (toggle F (Upper.turn v.pin b))).trans (pairing A) := by
  rw [op,op,Upper.turn_effect,bundle_contact]
  rfl

def renew (B : Base V n) (D : V → Act F n) (b : V → Fin n) (J : V → Form F (Fin n → F))
    (g : V) := (D g).replace (B.price g) (B.axis g) (b g) (J g)

theorem Stored.renewed {b : V → Fin n} {J : V → Form F (Fin n → F)}
    (u : Stored o.prior e B D k)
    (lay : Assign o.1.2 f σ)
    (off : ∀ g, Offered (o.atLeaf (B.axis g).val) (B.area g) (b g) (J g))
    (ok : ∀ g, B.legal g (renew B D b J g)) :
    Stored o.run (f.trans e) B (renew B D b J) (k+1) := by
  have read (g : V) : o.run.leaf (B.axis g).val = (o.atLeaf (B.axis g).val).next :=
    steps_at o.prior.list (empty F) (fun j => (o.atLeaf j).next) _ _ (u.roots.member g)
  refine ⟨u.link.shrink lay,u.roots,u.sign,?_,?_,u.cap.trans (Nat.le_succ _)⟩
  · intro g
    rw [read]
    exact patched (d:=o.atLeaf (B.axis g).val) (u.localData g) (u.sign g)
      (off g) (ok g).held.current (ok g)
  intro g
  rw [read]
  exact (step_bound _).trans (Nat.add_le_add_right (u.span g) 1)

/-! Identify each visible virtual leaf with one fixed hidden domain, allowing arbitrary changes in the order of surviving axes. -/
section
open Crop
variable {c : Upper (Fin m)} {β : Spin.Structure (Fin m)}
  {ρ φ ψ : Fin m → Fin m} {π χ τ χ₁ : Fin m → ℤ} {H : Form F (Fin m → F)}
  {c' : Upper (Fin t)} {ρ' : Fin t → Fin t} {π' χ' : Fin t → ℤ}

structure Position (e : Fin m ↪ Fin n) (B : Base V n) (D : V → Act F n)
    (g : V) (l : ℤ) (β : Spin.Structure (Fin m)) (ρ : Fin m → Fin m)
    (π χ : Fin m → ℤ) : Prop where
  reach : B.area g ⊆ Set.range e
  zone : ∀ i, e i ∈ B.area g ↔ i ∈ β.zone
  pin : ∀ i ∈ β.zone, e (ρ i) = (D g).pin
  fee : ∀ i ∈ β.zone,
    π i = stretch (edge (B.axis g) (D g).pin (B.price g)) (D g).pin l (e i)
  hue : ∀ i ∈ β.zone, χ i = edge (B.axis g) (D g).pin B.side (e i)

structure Synced (e : Fin m ↪ Fin n) (B : Base V n) (D : V → Act F n)
    (c : Upper (Fin m)) (ρ : Fin m → Fin m) (π χ : Fin m → ℤ) : Prop where
  valid : ∀ g, B.legal g (D g)
  hit : ∀ g, ∃ l β, c.Site l β ∧ Position e B D g l β ρ π χ
  all : ∀ i ∈ c.hidden, ∃ g, e i ∈ B.area g

theorem Synced.hidden (h : Synced e B D c ρ π χ) (i : Fin m) :
    i ∈ c.hidden ↔ ∃ g, e i ∈ B.area g := by
  refine ⟨h.all i,?_⟩
  rintro ⟨g,v⟩
  obtain ⟨_,_,s,q⟩ := h.hit g
  exact s.below ((q.zone i).mp v)

theorem Position.home (h : Position e B D g l β ρ π χ) :
    ∃ i ∈ β.zone, e i = B.axis g := by
  obtain ⟨i,r⟩ := h.reach (B.mem g)
  exact ⟨i,(h.zone i).mp (r.symm ▸ B.mem g),r⟩

theorem Position.agree (h : Position e B D g l β ρ π χ)
    (y : ∀ i ∈ β.zone, ρ i = φ i ∧ π i = τ i ∧ χ i = χ₁ i) :
    Position e B D g l β φ τ χ₁ := by
  refine ⟨h.reach,h.zone,?_,?_,?_⟩
  · intro i q;rw [← (y i q).1,h.pin i q]
  · intro i q;exact (y i q).2.1.symm.trans (h.fee i q)
  intro i q;exact (y i q).2.2.symm.trans (h.hue i q)

theorem Synced.agree (h : Synced e B D c ρ π χ)
    (y : ∀ i ∈ c.hidden, ρ i = φ i ∧ π i = τ i ∧ χ i = χ₁ i) :
    Synced e B D c φ τ χ₁ := by
  refine ⟨h.valid,?_,h.all⟩
  intro g
  obtain ⟨l,β,t,z⟩ := h.hit g
  exact ⟨l,β,t,z.agree (fun i q => y i (t.below q))⟩

/-! Reindexing after singleton elimination preserves every virtual leaf and its records. -/
theorem preserve_site (w : UpperFrame f c c') (u : c.Site l β) :
    ∃ β', c'.Site l β' ∧ Crop.Frame f β β' := by
  induction w with
  | real => exact False.elim u
  | cut _ a =>
    obtain ⟨rfl,rfl⟩ := u
    exact ⟨_,⟨rfl,rfl⟩,a⟩
  | merge _ _ p q =>
    rcases u with u|u
    · obtain ⟨_,a,b⟩ := p u
      exact ⟨_,.inl a,b⟩
    obtain ⟨_,a,b⟩ := q u
    exact ⟨_,.inr a,b⟩
  | rise _ _ p => exact p u

theorem Position.crop {β' : Spin.Structure (Fin t)}
    (h : Position e B D g l β ρ π χ)
    (w : Crop.Frame f β β') (s : β.zone ⊆ Set.range f)
    (y : ∀ i ∈ β'.zone, f (ρ' i) = ρ (f i) ∧ π' i = π (f i) ∧ χ' i = χ (f i)) :
    Position (f.trans e) B D g l β' ρ' π' χ' := by
  refine ⟨?_,fun i => (h.zone (f i)).trans w.mem.symm,?_,?_,?_⟩
  · intro i a
    obtain ⟨j,rfl⟩ := h.reach a
    obtain ⟨k,rfl⟩ := s ((h.zone j).mp a)
    exact ⟨k,rfl⟩
  · intro i a
    exact (congrArg e (y i a).1).trans (h.pin (f i) (w.mem.mp a))
  · intro i a
    exact (y i a).2.1.trans (h.fee (f i) (w.mem.mp a))
  intro i a
  exact (y i a).2.2.trans (h.hue (f i) (w.mem.mp a))

theorem Synced.crop (h : Synced e B D c ρ π χ)
    (w : UpperFrame f c c') (s : c.zone ⊆ Set.range f)
    (y : ∀ i ∈ c'.hidden, f (ρ' i) = ρ (f i) ∧ π' i = π (f i) ∧ χ' i = χ (f i)) :
    Synced (f.trans e) B D c' ρ' π' χ' := by
  refine ⟨h.valid,?_,fun i v => h.all _ (w.hidden.mp v)⟩
  intro g
  obtain ⟨l,β,d,z⟩ := h.hit g
  obtain ⟨β',t,m⟩ := preserve_site w d
  exact ⟨l,β',t,z.crop m (d.zone.trans s) (fun i q => y i (t.below q))⟩

/-! Pull back cut self-contacts from the current axis space while retaining the original addresses. -/
section
variable {D' : V → Act F n} {Z₀ W : List (Fin m)}

def project (F : Type) [Field F] (e : Fin m ↪ Fin n) (L : Set (Fin n)) :
    (Fin n → F) →ₗ[F] (Fin m → F) where
  toFun x i := if e i ∈ L then x (e i) else 0
  map_add' := by intro x y; funext i; by_cases r : e i ∈ L <;> simp [r]
  map_smul' := by intro a x; funext i; simp [mul_ite]

def localForm (e : Fin m ↪ Fin n) (L : Set (Fin n)) (H : Form F (Fin m → F)) :=
  H.pull (project F e L)

theorem project_at {j : Fin m} (v : e j ∈ L) :
    project F e L (axis F (e j)) = axis F j := by
  funext i
  by_cases g : i = j
  · subst i; simp [project,v,axis]
  simp [project,axis,g,show e i ≠ e j from fun r => g (e.injective r)]

theorem project_off (e : Fin m ↪ Fin n) (h : i ∉ L) :
    project F e L (axis F i) = 0 := by
  funext j
  by_cases g : e j = i
  · simp [project,g,h]
  simp [project,axis,g]

theorem local_entry {i j : Fin m} (u : e i ∈ L) (v : e j ∈ L) :
    (localForm e L H).val (axis F (e i)) (axis F (e j)) = H.val (axis F i) (axis F j) := by
  change H.val (project F e L _) (project F e L _) = _
  rw [project_at u,project_at v]

theorem local_off (e : Fin m ↪ Fin n) (H : Form F (Fin m → F))
    (i : Fin n) (h : i ∉ L) : (localForm e L H).val (axis F i) = 0 := by
  apply LinearMap.ext
  intro x
  change H.val (project F e L _) _ = 0
  rw [project_off e h,map_zero,LinearMap.zero_apply]

theorem local_legal (w : L ⊆ Set.range e) (h : Legal π χ H)
    (q : ∀ i, e i ∈ L → π i = p (e i) ∧ χ i = s (e i)) :
    Legal p s (localForm e L H) := by
  intro i j b
  by_cases t : i ∈ L
  case neg => exact False.elim (b (by rw [local_off e H i t];rfl))
  by_cases v : j ∈ L
  case neg => exact False.elim (b (by rw [Form.skew,local_off e H j v,LinearMap.zero_apply,neg_zero]))
  obtain ⟨i,rfl⟩ := w t
  obtain ⟨j,rfl⟩ := w v
  rw [local_entry t v] at b
  simpa only [(q i t).1,(q i t).2,(q j v).1,(q j v).2] using h i j b

/-! A change of the visible pin fixes the new orientation on the entire virtual leaf. -/
def Changing (e : Fin m ↪ Fin n) (B : Base V n) (D : V → Act F n) (g : V)
    (β : Spin.Structure (Fin m)) (φ : Fin m → Fin m) (Z₀ : List (Fin m)) (b : Fin n) :=
  b ∈ B.area g ∧ ∀ i ∈ β.zone,
    e (φ i) = b ∧ (i ∈ Z₀ ↔ e i ∈ Upper.turn (D g).pin b)

theorem Position.decide (h : Position e B D g l β ρ π χ) (v : c.Site l β)
    (w : c.Changed ρ φ Z₀) :
    ∃ b, Changing e B D g β φ Z₀ b := by
  obtain ⟨i,a,j,b,k⟩ := v.changed w
  have z : (D g).pin = e i := (h.pin i a).symm.trans (congrArg e (k i a).1)
  refine ⟨e j,(h.zone j).mpr b,?_⟩
  intro q r
  refine ⟨congrArg e (k q r).2.1,?_⟩
  rw [(k q r).2.2,Upper.turn_mem,z]
  simp only [e.injective.eq_iff,ne_eq]

theorem Position.reoriented (h : Position e B D g l β ρ π χ) (q : c.Site l β)
    (v : Changing e B D g β φ Z₀ (D' g).pin) (w : ∀ i ∈ W, i ∉ c.zone) :
    Position e B D' g l β φ (twist (Z₀++W) π) (twist (Z₀++W) χ) := by
  refine ⟨h.reach,h.zone,fun i a => (v.2 i a).1,?_,?_⟩
  · intro i u
    rw [← Upper.turn_grades (B.axis g) (D g).pin (D' g).pin]
    simp [twist,h.fee i u,show i ∉ W from fun a => w i a (q.zone u),(v.2 i u).2]
  intro i u
  rw [← Upper.turn_signs (B.axis g) (D g).pin (D' g).pin]
  simp [twist,h.hue i u,show i ∉ W from fun a => w i a (q.zone u),(v.2 i u).2]

theorem Position.legal (h : Position e B D g l β ρ π χ) (y : Legal π χ H) :
    Legal (stretch (edge (B.axis g) (D g).pin (B.price g)) (D g).pin l)
      (edge (B.axis g) (D g).pin B.side) (localForm e (B.area g) H) :=
  local_legal h.reach y
    (fun i q => ⟨h.fee i ((h.zone i).mp q),h.hue i ((h.zone i).mp q)⟩)

/-! The correction read on each hidden block is precisely the localized postexchange form. -/
def products (e : Fin m ↪ Fin n) (B : Base V n) (D : V → Act F n)
    (b : V → Fin n) (H : Form F (Fin m → F)) :=
  renew B D b (fun g => localForm e (B.area g) H)

theorem Synced.turn (h : Synced e B D c ρ π χ)
    (p : ∀ l β, c.Site l β → 0 < l)
    (x : c.Changed ρ φ Z₀) (w : ∀ i ∈ W, i ∉ c.zone)
    (q : Legal (twist (Z₀++W) π) (twist (Z₀++W) χ) H) :
    ∃ b : V → Fin n, Synced e B (products e B D b H) c φ
      (twist (Z₀++W) π) (twist (Z₀++W) χ) ∧
      ∀ g i, e i ∈ B.area g → (i ∈ Z₀ ↔ e i ∈ Upper.turn (D g).pin (b g)) := by
  choose l β m pos using h.hit
  choose b z using fun g => (pos g).decide (m g) x
  let D' := products e B D b H
  have v (g) : Position e B D' g (l g) (β g) φ (twist (Z₀++W) π) (twist (Z₀++W) χ) :=
    (pos g).reoriented (m g) (z g) w
  refine ⟨b,⟨?_,fun g => ⟨_,_,m g,v g⟩,h.all⟩,fun g i u => ((z g).2 i (((pos g).zone i).mp u)).2⟩
  intro g
  exact Act.output (v:=D g) (a:=B.axis g) (p:=B.price g) (s:=B.side)
    (A:=localForm e (B.area g) H) (z g).1 (p _ _ (m g))
    (h.valid g) ((v g).legal q) (local_off e H)

theorem Stored.offered {b : V → Fin n}
    (h : Synced e B (products e B D b H) c φ π χ)
    (d : Stored o.prior e B D k)
    (a : ∀ i ∈ c.hidden, o.2.1 i.val = (φ i).val)
    (z : Flip.Encodes o.2.2 (physical H) σ) (g : V) :
    Offered (o.atLeaf (B.axis g).val) (B.area g) (b g) (localForm e (B.area g) H) := by
  obtain ⟨l,β,m,u⟩ := h.hit g
  obtain ⟨i,r,w⟩ := u.home
  refine ⟨?_,?_⟩
  · change o.prior.route.2.1 (o.2.1 (o.prior.route.2.2 (B.axis g).val)) = _
    rw [← w,d.link.pos,a _ (m.below r),d.link.label]
    exact congrArg Fin.val (u.pin i r)
  intro i v j y
  obtain ⟨i,rfl⟩ := u.reach v
  obtain ⟨j,rfl⟩ := u.reach y
  change Flip.cell o.2.2 (o.prior.route.2.2 (e i).val) (o.prior.route.2.2 (e j).val) = _
  rw [d.link.pos,d.link.pos,z.read,local_entry v y]
  rfl

/-! D.2. Synchronized transition across exchange, self-contact absorption and address compaction. -/
structure Change (e : Fin m ↪ Fin n) (B : Base V n) (D D' : V → Act F n)
    (H : Form F (Fin m → F)) (Z₀ : List (Fin m)) : Prop where
  update : D' = products e B D (fun g => (D' g).pin) H
  mask : ∀ g i, e i ∈ B.area g → (i ∈ Z₀ ↔ e i ∈ Upper.turn (D g).pin (D' g).pin)

theorem Change.identity (x : Change e B D D' H Z₀) (g : V) :
    (D' g).op (B.axis g) =
      (((D g).op (B.axis g)).trans (toggle F (Upper.turn (D g).pin (D' g).pin))).trans
        (pairing (localForm e (B.area g) H)) := by
  conv_lhs => rw [x.update]
  exact Act.full (D g) (B.price g) (B.axis g) (D' g).pin _

theorem Stored.exchange
    (d : Stored o.prior e B D k)
    (h : Synced e B D c ρ π χ)
    (p : ∀ l β, c.Site l β → 0 < l)
    (x : c.Changed ρ φ Z₀) (w : ∀ i ∈ W, i ∉ c.zone)
    (q : Legal (twist (Z₀++W) π) (twist (Z₀++W) χ) H)
    (a : ∀ i ∈ c.hidden, o.2.1 i.val = (φ i).val)
    (z : Flip.Encodes o.2.2 (physical H) σ)
    (lay : Assign o.1.2 f σ)
    (y : UpperFrame f c c') (s : c.zone ⊆ Set.range f)
    (r : ∀ i ∈ c'.hidden, f (ρ' i) = φ (f i) ∧ π' i = twist (Z₀++W) π (f i) ∧
      χ' i = twist (Z₀++W) χ (f i)) :
    ∃ D', Stored o.run (f.trans e) B D' (k+1) ∧
      Synced (f.trans e) B D' c' ρ' π' χ' ∧ Change e B D D' H Z₀ := by
  obtain ⟨b,g,m⟩ := h.turn p x w q
  have j := Stored.offered g d a z
  exact ⟨_,d.renewed lay j g.valid,g.crop y s r,⟨rfl,m⟩⟩

end

end

end Ledger

end NR53.Wedge.Spin.Deferred
