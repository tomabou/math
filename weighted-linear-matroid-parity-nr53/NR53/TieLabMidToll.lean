import NR53.TieLabMidPull
import NR53.RestartNames

/-! Both the physical pair changes and the full dictionary changes stay within the lower cells. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle
open Matrix Finset Skew Skew.Hubs Front Wedge Phys Classical
open Wedge.Spin Phys.Reader Phys.Reader.Collect.ByOwner Branched
open Ordinary Phase NR53.Repair.Actual.Forest
variable {F : Type} [Field F] [DecidableEq F] {r p h n : ℕ}
  {A : Mat F r p} {J V : Selection p} {S : Selection r}
  {w : Fin p → ℤ} {L : Prices r h} {d : ℕ} {v : Addr} {l : Answer}
  {τ : Reprice.Task (Ordinary.Name p S) n} {a : Layout p S n}
  {C K G D : Matrix (Fin n) (Fin n) F}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)} {g : Fin n → Fin n}
  {z : Cabinet F} {x y : Tableau F} {κ κ' : Replace.Packet F} {b : Bool}
  {H : Form F (Fin n → F)}
  {α β γ : Spin.Structure (Fin n)} {π P Q : Fin n → ℤ}
  {side : Fin n → Bool} {Y : FamilyOut F (Fin n)}
  {A₀ A₁ B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {heads labels : Mem ℕ} {i j : Fin n}
local notation "rc" => (Sum.inl : Fin p → Name p S)
open Postorder Postorder.Split Branched.Refill Branched.Rescan.Renew
open Phys.Reader.Collect.Balance
variable {old newer : Mem Bool} {cap : ℕ} {s : Raise.Batch F} {z' : Cabinet F}
  {C₀ : Matrix (Fin n) (Fin n) F}

section
open Retie
variable {O : Form F (Fin n → F)} {op : Sparse.Diagonal F}
  {y₀ : Raise.Done F}

theorem BoardReady.internalG [NeZero n] (t : BoardReady τ A w L J l s α Q B)
    (e : Keyed α g) (p : BasisMove (Branched.layout τ) G) : Internal g G := by
  intro i j h
  rcases p.group _ _ h with rfl|⟨k,b,c,rfl,rfl⟩
  · rfl
  have m : (Branched.layout τ).leg (k,b) ∈ α.zone := by
    rw [t.sites.zone]; exact ⟨_,rfl⟩
  exact e.local _ _ ((t.tags _ m _).mpr (t.siblings k b c))

theorem BoardReady.internalD [NeZero n] (t : BoardReady τ A w L J l s α Q B)
    (e : Keyed α g)
    (v : Renewed s (Branched.layout τ) α β Q P B A₁ G D O y₀ op) : Internal g D := by
  obtain ⟨_,k⟩ := t.tape.kept
  obtain ⟨_,y⟩ := v.joined.kept
  have d := v.joined.motion
  have c : Contained g β := fun i j h => e.local _ _ (d.move.nest _ _ h)
  exact v.joined.between.pull.recover (local_built y.taped.built c)
    (mat_bij d.target (vac_ne d.into.one)).1
    (local_relabel (local_built k.taped.built e.local) (t.internalG e d.gauge))

/-! The prescribed local solver determines the new full congruence even on unpaid exterior contacts. -/
structure Linked (z : Cabinet F) (K : Matrix (Fin n) (Fin n) F)
    (M : (Fin n → F) →ₗ[F] (Fin n → F)) (x : Tableau F) (β : Spin.Structure (Fin n))
    (P : Fin n → ℤ) (A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F))
    (G D : Matrix (Fin n) (Fin n) F) (κ' : Replace.Packet F)
    (H : Form F (Fin n → F)) : Prop where
  kept : ∃ U, Kept (orderTag n κ').Known true 0 β (leafValues n x) P (shades n x) U A₁
  size : κ'.1 = β.nodes
  other : ∀ i ∉ β.zone, P i = leafValues n x i
  sub : Contained (currentPin n z) β
  shift : Retie.Between (shade n z) (evalAt n z.1.1.1.2) P (Gauge.relabel M G) (mat A₁) D
  localD : Internal (currentPin n z) D
  blank : Spin.Blank β H
  form : physical (forestForm H A₁) = readable n x
  chart : readable n x = Uncut.change (transport D K) (mat A₁)
  legal : ∀ i ∈ β.zone, ∀ j, currentPin n z i = currentPin n z j →
    H.val (axis F i) (axis F j) ≠ 0 → 0 ≤ P i + P j

set_option maxHeartbeats 900000 in
theorem Sliced.linked [NeZero n] (e : Sliced τ z K M x s α Q B C)
    (t : BoardReady τ A w L J l s α Q B)
    (v : Renewed s (Branched.layout τ) α β Q P B A₁ G D O y₀ op) :
    ∃ H, Linked z K (Gauge.relabel M (changeOf τ x (slips z))) y₀.1 β P A₁ G (D*C) y₀.2.1 H := by
  obtain ⟨H,m,h⟩ := t.tape.field
  have b := v.joined
  have d := b.motion
  have u := b.between
  have c := t.internalD e.keyed v
  obtain ⟨r,j⟩ := joined d m
  have p : shades n y₀.1 = shades n s.start := by rw [shades,shades,v.tint]
  change Retie.Between (readColors n s.start) _ _ _ _ _ at u
  rw [e.colors] at u
  refine ⟨_,?_,b.count,b.other,fun i j h => e.keyed.local _ _ (d.move.nest i j h),
    ⟨u.unit.mul e.basis.unit,u.pull.comp (fun w => e.basis.pull (Gᵀ *ᵥ w)),
      u.keep.comp e.basis.keep,preserves_mul e.basis.shade u.shade⟩,
    c.comp e.localD,r,?_,?_,?_⟩
  · rw [p];exact b.kept
  · rw [j,h,v.chart]
  · rw [v.chart,e.chart,← transport_comp,u.pull.change,Gauge.relabel_chart]
  intro i t' j y z
  rw [d.move.size] at t'
  have f := e.keyed.blank c m i j ((e.keyed _ t' _).mpr y)
  change O.val _ _ + (Forest.rest D H).val _ _ ≠ 0 at z
  rw [f,add_zero] at z
  exact (d.legal _ _ z).1

end

/-! Recognize all real matroid pairs and enumerate the zero-slot dummy pairs. -/
section
open Restart

theorem matched [NeZero n] (t : α.zone ⊆ realm τ)
    (c : ∀ V, α.Closed ((Branched.layout τ).order V)) : respects (Recording.label τ) α := by
  induction α with
  | void => trivial
  | pair i j =>
    obtain ⟨⟨k,b⟩,rfl⟩ := t (.inl rfl)
    let a := Branched.layout τ
    have z := (show a.leg (k,b) ∈ a.order {k} ↔ j ∈ a.order {k} from c _)
    rw [leg_test,leg_test] at z
    rcases z.mp (by cases b <;> simp) with rfl|rfl <;>
      change Recording.label τ (a.leg _) = Recording.label τ (a.leg _) <;>
      apply (Gauge.names τ _ _).mpr <;> simp [a,Branched.layout,Reprice.Task.name]
  | merge _ _ x y =>
    exact ⟨x (Set.subset_union_left.trans t) (fun i => (c i).1),
      y (Set.subset_union_right.trans t) (fun i => (c i).2)⟩
  | stretchBy _ _ x => exact x t c

def extras (τ : Reprice.Task (Ordinary.Name p S) n) (Z : Finset ↥S) :=
  {i | ∃ a ∈ Z, Recording.label τ i = gate τ a}

theorem outside_root {a : ↥S} (h : Recording.label τ i = gate τ a) : i ∉ realm τ := by
  rcases (gate_part τ a i).mp h with rfl|rfl
  · exact unit_out _ _
  exact gate_out _ _

theorem extras_zone (τ : Reprice.Task (Ordinary.Name p S) n) :
    realm τ ∪ extras τ univ = Set.univ := by
  ext i
  refine iff_of_true ?_ trivial
  by_cases c : i ∈ realm τ
  · exact .inl c
  obtain ⟨a,h⟩ := Restart.external c
  exact .inr ⟨a,mem_univ _,(gate_part τ a i).mpr h⟩

theorem extras_succ (τ : Reprice.Task (Ordinary.Name p S) n) (Z : Finset ↥S) (a : ↥S) :
    realm τ ∪ extras τ (insert a Z) =
      (realm τ ∪ extras τ Z) ∪ ({gate τ a,Units τ a} : Set (Fin n)) := by
  ext i
  simp only [extras,Set.mem_union,Set.mem_ofPred_eq,mem_insert,or_and_right,exists_or,
    exists_eq_left,gate_part,Set.mem_insert_iff,Set.mem_singleton_iff]
  constructor
  · rintro (h|h|h)
    · exact .inl (.inl h)
    · exact .inr h.symm
    exact .inl (.inr h)
  rintro ((h|h)|h)
  · exact .inl h
  · exact .inr (.inr h)
  exact .inr (.inl h.symm)

/-! Dummy components carry no interior contacts in the full transformed dictionary. -/
section
variable {f : Fin n → Pile F}

theorem Roots.group (u : Roots (Recording.label τ) g side P f K M)
    (i j : Fin n) (m : Recording.label τ i = Recording.label τ j) : g i = g j :=
  (show g j = g i from (u.trees _ (u.fixed i)).closed i rfl j m).symm

theorem Roots.dummy (u : Roots (Recording.label τ) g side P f K M)
    (t : Separate (realm τ) g f) (m : i ∉ realm τ) (e : g i = g j) :
    K i j = 0 := by
  have q := u.trees _ (u.fixed i)
  cases q with
  | node _ _ _ y _ _ _ =>
    exact False.elim ((y.exists_at i rfl).ne' (t.flat i m))
  | leaf _ _ _ b y =>
    have h := b i rfl j e.symm
    change (M (axis F i)) ⬝ᵥ K *ᵥ (M (axis F j)) = 0 at h
    dsimp only at y
    rw [y i rfl,y j e.symm,axis_dot] at h
    exact (dot_axis (K i) j).symm.trans h

theorem Roots.empty (u : Roots (Recording.label τ) g side P f K M)
    (t : Separate (realm τ) g f) (d : Internal g D)
    (m : i ∉ realm τ) (e : g i = g j) :
    transport D K i j = 0 := by
  by_contra h
  obtain ⟨l,k,x,y,v⟩ := transport_trace h
  refine v (u.dummy t ?_ ((d i l x).symm.trans (e.trans (d j k y))))
  rwa [t.closed l,← d _ _ x,← t.closed i]

theorem Linked.empty [NeZero n] (a : Linked z K N x β P B G D κ H)
    (v : β.zone = realm τ)
    (u : Roots (Recording.label τ) (currentPin n z) side Q (piles n z) K M)
    (t : Separate (realm τ) (currentPin n z) (piles n z))
    (m : i ∉ realm τ) (e : Recording.label τ i = Recording.label τ j) :
    H.val (axis F i) (axis F j) = 0 := by
  obtain ⟨_,k⟩ := a.kept
  have y : ¬β.together i j := fun h => m (v ▸ (Spin.Structure.member h).1)
  exact (Retie.read_back k a.size a.blank (a.form.trans a.chart) i j y).trans
    (u.empty t a.localD m (u.group i j e))

end

/-! Adjoin one dormant pair to the certificate without adding a page to the physical tape. -/
section
variable {σ : Fin n → ℤ}

structure Appended (τ : Reprice.Task (Ordinary.Name p S) n) (Z : Finset ↥S)
    (β γ : Spin.Structure (Fin n)) (π P σ : Fin n → ℤ)
    (κ : Replace.Packet F) (A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F))
    (H : Form F (Fin n → F)) (g : Fin n → Fin n) : Prop where
  area : γ.zone = realm τ ∪ extras τ Z
  size : κ.1 = γ.nodes
  grow : ∀ i j, β.together i j → γ.together i j
  label : respects (Recording.label τ) γ
  sub : Contained g γ
  blank : Spin.Blank γ H
  kept : ∃ U, Kept (orderTag n κ).Known true 0 γ π P σ U A₁

set_option maxHeartbeats 600000 in
theorem Appended.one {Z : Finset ↥S} {a : ↥S}
    (u : Appended τ Z β γ π P σ κ A₁ H g) (m : a ∉ Z)
    (off : ∀ i ∉ realm τ, P i = π i) (odd : ∀ i, σ i % 2 = 1)
    (pair : ∀ i j, Recording.label τ i = Recording.label τ j → g i = g j)
    (zero : ∀ i ∉ realm τ, ∀ j, Recording.label τ i = Recording.label τ j →
      H.val (axis F i) (axis F j) = 0) :
    Appended τ (insert a Z) β (.merge γ (.pair (gate τ a) (Units τ a))) π P σ κ A₁ H g := by
  let L : Set (Fin n) := {gate τ a,Units τ a}
  have e (i) (h : i ∈ L) : Recording.label τ i = gate τ a :=
    (gate_part τ a i).mpr (Or.symm h)
  have f (i) (h : i ∈ L) := outside_root (e i h)
  obtain ⟨_,k⟩ := u.kept
  have y : Disjoint γ.zone L := by
    rw [u.area]
    apply Set.disjoint_left.mpr
    intro i v t
    rcases v with v|⟨b,w,v⟩
    · exact f i t v
    exact m ((gate_inj τ (v.symm.trans (e i t))) ▸ w)
  refine ⟨?_,u.size,fun i j v => .inl (u.grow i j v),⟨u.label,?_⟩,?_,?_,?_⟩
  · rw [extras_succ,← u.area]; rfl
  · exact (gate_label _ _).trans (unit_label _ _).symm
  · intro i j t
    exact Or.elim t (u.sub _ _) (fun h => pair i j ((e i h.1).trans (e j h.2).symm))
  · intro i j t
    exact Or.elim t (u.blank _ _) (fun h =>
      zero i (f i h.1) j ((e i h.1).trans (e j h.2).symm))
  exact ⟨_,.merge k (.pair (gate_pair τ a) (fun i h => (off _ (f i h)).symm) odd) y⟩

/-! Complete the certified forest on the omitted axes and restrict sign inequalities to the current cells. -/
theorem Linked.append_all [NeZero n] (b : Linked z K N x β P B G D κ H)
    (v : Branched.Aligned (Branched.layout τ) β)
    (u : Roots (Recording.label τ) (currentPin n z) side Q (piles n z) K M)
    (t : Separate (realm τ) (currentPin n z) (piles n z)) (Z : Finset ↥S) :
    ∃ γ, Appended τ Z β γ (leafValues n x) P (shades n x) κ B H (currentPin n z) := by
  have y : β.zone = realm τ := v.zone
  induction Z using Finset.induction_on with
  | empty =>
    exact ⟨β,by simp [extras,y],b.size,fun _ _ v => v,matched y.subset v.closed,
      b.sub,b.blank,b.kept⟩
  | @insert a Z m ih =>
    obtain ⟨γ,k⟩ := ih
    exact ⟨_,k.one m (fun i e => b.other i (by rwa [y]))
      (Branched.sign_odd _) u.group (fun i h j e => b.empty y u t h e)⟩

theorem Linked.positive [NeZero n] (b : Linked z K N x β P B G D κ H)
    (v : Branched.Aligned (Branched.layout τ) β)
    (u : Roots (Recording.label τ) (currentPin n z) side Q (piles n z) K M)
    (t : Separate (realm τ) (currentPin n z) (piles n z))
    (e : currentPin n z i = currentPin n z j) (w : ¬β.together i j)
    (h : transport D K i j ≠ 0) : 0 ≤ P i + P j := by
  obtain ⟨_,k⟩ := b.kept
  have m : i ∈ β.zone := by
    rw [v.zone]
    by_contra a
    exact h (u.empty t b.localD a e)
  exact b.legal i m j e (fun a => h
    ((Retie.read_back k b.size b.blank (b.form.trans b.chart) i j w).symm.trans a))

end

/-! All physical axes are represented at the new cut, including the zero-slot pairs. -/
structure Post (τ : Reprice.Task (Ordinary.Name p S) n) (g : Fin n → Fin n)
    (x : Tableau F) (κ : Replace.Packet F) (β : Spin.Structure (Fin n)) (P : Fin n → ℤ)
    (B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)) (K : Matrix (Fin n) (Fin n) F)
    (H : Form F (Fin n → F)) : Prop where
  all : β.zone = Set.univ
  pairs : respects (Recording.label τ) β
  size : κ.1 = β.nodes
  kept : ∃ U, Kept (orderTag n κ).Known true 0 β (leafValues n x) P (shades n x) U B
  blank : Spin.Blank β H
  form : physical (forestForm H B) = readable n x
  chart : readable n x = Uncut.change K (mat B)
  sub : Contained g β
  legal : ∀ i j, g i = g j → ¬β.together i j → K i j ≠ 0 → 0 ≤ P i + P j

theorem Linked.post [NeZero n] (b : Linked z K N x β P B G D κ H)
    (v : Branched.Aligned (Branched.layout τ) β)
    (u : Roots (Recording.label τ) (currentPin n z) side Q (piles n z) K M)
    (t : Separate (realm τ) (currentPin n z) (piles n z)) :
    ∃ γ, Post τ (currentPin n z) x κ γ P B (transport D K) H := by
  obtain ⟨γ,j⟩ := b.append_all v u t univ
  exact ⟨γ,j.area.trans (extras_zone _),j.label,j.size,j.kept,j.blank,b.form,b.chart,j.sub,
    fun i k e f => b.positive v u t e (mt (j.grow i k) f)⟩

/-! Prices on dormant pairs are unchanged and all new pair totals are even. -/
section
variable {y₀ : Raise.Done F} {op : Sparse.Diagonal F} {O : Form F (Fin n → F)}

theorem Roots.off_values
    (u : Roots (Recording.label τ) (currentPin n z) (shade n z)
      (evalAt n z.1.1.1.2) (piles n z) K M)
    (t : Separate (realm τ) (currentPin n z) (piles n z))
    (e : i ∉ realm τ) : Repair.length (piles n z i) = 0 ∧
    leafPrice n z i = evalAt n z.1.1.1.2 i := by
  have m := t.flat i e
  have r := (u.valid i).head.mpr m
  simp [Repair.length,leafPrice,startPrices,originalPrice,buried,m,r,Phys.adjust]

theorem Renewed.off_value (v : Renewed s (Branched.layout τ) α β Q P B A₁ G D O y₀ op)
    (f : Sliced τ z K M x s α Q B C)
    (w : Branched.Aligned (Branched.layout τ) α)
    (u : Roots (Recording.label τ) (currentPin n z) (shade n z)
      (evalAt n z.1.1.1.2) (piles n z) K M)
    (t : Separate (realm τ) (currentPin n z) (piles n z))
    (l : leafValues n x = leafPrice n z) (e : i ∉ realm τ) :
    leafValues n y₀.1 i = evalAt n z.1.1.1.2 i := by
  obtain ⟨r,q⟩ := u.off_values t e
  have h := f.time i
  rw [l,q,r] at h
  have c : i ∉ α.zone := by rwa [w.zone]
  change y₀.1.2 i.val = _
  rw [← v.stable i c]
  change leafValues n s.start i = _
  exact sub_eq_zero.mp (abs_nonpos_iff.mp ((le_add_of_nonneg_right
    (Int.natCast_nonneg _)).trans h))

theorem make_toll [NeZero n] (v : Rates (Branched.layout τ) J w L π)
    (u : Roots (Recording.label τ) g side P (piles n z) K M)
    (e : ∀ i ∉ realm τ, π i = P i) :
    ∃ ν : Reprice.Task (Ordinary.Name p S) n, Recording.label ν = Recording.label τ ∧
      Tolls ν π := by
  have ev : ∀ j, (π (τ.fst j) + π (τ.snd j)) % 2 = 0 := by
    rintro (j|a)
    · change (π ((Branched.layout τ).leg (j,false)) + π ((Branched.layout τ).leg (j,true))) % 2 = 0
      rw [v.pair,pairFee]
      split <;> omega
    change (π (Units τ a) + π (gate τ a)) % 2 = 0
    rw [e _ (unit_out _ _),e _ (gate_out _ _)]
    have j := u.group _ _ ((unit_label τ a).trans (gate_label τ a).symm)
    have h := u.parity (Units τ a)
    rw [j] at h
    have m := congrArg Fin.val (h.symm.trans (u.parity (gate τ a)))
    simp only [tint] at m
    omega
  exact ⟨⟨τ.place,fun j => π (τ.fst j) + π (τ.snd j),ev,τ.viable⟩,rfl,fun _ => rfl⟩

end

end

end NR53.Repair.Actual.Middle
