import NR53.InitLabPeriodBook
import NR53.GroveTree
import NR53.InitLabPeriodPrint

/-! Disjoint virtual leaves share a single region whose reserved subregions are pairwise disjoint. The carrier exists also in the empty case. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Finset Front Phys Phys.Bands Phys.Bands.Level
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
    {n D d e u r m N t : ℕ} {x : Cabinet F} {h : Pile F} {i j k a b : Fin n}
open Matrix Skew Skew.Hubs Wedge Wedge.Recover Packing
open scoped Classical
variable {C : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n}
  {s : Fin n → ℤ} {l : IndexStack F} {H p : ℕ}
  {α : Fin n → Fin p → Prop} {f : Fin n → Prop}
  {A : Tagged F (Fin n) (Fin p)} {v : Inventory F (Fin p) n}
open Recovery
variable {M : Finset (Fin n)} {Y E : Finset (Sample (Fin n))}
  {L : Set (Fin n)} {π ρ : Fin n → ℤ}
  {y : Recovery.Labels.Name (Recovery.Book F)} {R : Region}

section
variable {V : Type} [Fintype V] {j : V → Fin n} {L : V → Set (Fin n)}
  {A : V → Tagged F (Fin n) (Fin p)} {t : V → ℕ}
  {π : V → Fin n → ℤ} {Y : V → Finset (Sample (Fin n))}

theorem forest (g : ∀ i, SlotWitness M s (π i) (j i) (t i) (L i) (A i) l (Y i))
    (apart : ∀ i k, i ≠ k → Disjoint (L i) (L k)) :
    Sample.Parts M Set.univ (fun i => IndexStack.node M (j i) (L i)) Y := by
  refine ⟨fun i _ => (g i).past,?_⟩
  intro i _ k _ h
  exact disjoint_left.mpr (fun _ a b =>
    Set.disjoint_left.mp (apart i k h) (mem_filter.mp a).2 (mem_filter.mp b).2)

structure CommonBook (R : Region) (v : V → R.H) (M : Finset (Fin n))
    (l : IndexStack F) (π : V → Fin n → ℤ) (s : Fin n → ℤ) (j : V → Fin n)
    (t : V → ℕ) (L : V → Set (Fin n)) (A : V → Tagged F (Fin n) (Fin p)) : Prop where
  mass : R.m = massOf M
  scale : n+1 ≤ R.N ∧ R.N ≤ 12*(n+1)
  apart : ∀ i k, i ≠ k → Disjoint (R.S (v i)) (R.S (v k))
  valid : ∀ i, (R.S i).Nonempty
  pages : ∀ i, Pages ((massOf M,p),(l.2.1 (j i).val (t i)).head,l.2.2)
    (R.atNode (v i)) (A i) (j i) (L i) (π i) s

set_option maxHeartbeats 800000 in
theorem common_book (g : ∀ i, SlotWitness M s (π i) (j i) (t i) (L i) (A i) l (Y i))
    (apart : ∀ i k, i ≠ k → Disjoint (L i) (L k)) (lim : n ≤ 4*(massOf M+p+1)) :
    ∃ (R : Region) (v : V → R.H), CommonBook R v M l π s j t L A := by
  have r := forest g apart
  obtain ⟨q⟩ := Packing.model r.forest
  have e (i) := r.outside (j:=i) (Set.mem_univ i)
  let key (i) := Sample.key M ((e i).sub (g i).latest)
  have last (i) : q.high (key i) = IndexStack.node M (j i) (L i) :=
    r.finish (Set.mem_univ i) (g i).latest q.toEnds
  refine ⟨q.region none,fun i => some (key i,q.mode (key i)),q.mass _,q.scale _,?_,
    Grove.live,fun i => (g i).pages q (e i) lim (last i)⟩
  intro i k h
  apply q.toEnds.grove.separated (u:=(key i,q.mode (key i))) (v:=(key k,q.mode (key k)))
  change Disjoint (q.high (key i)).1 (q.high (key k)).1
  rw [last,last]
  exact r.separate i (Set.mem_univ _) k (Set.mem_univ _) h

end

/-! The tagged family and the actual positive-length card give the same installed family after forgetting IDs. Every positive stretch uses the original page. -/
section
open Spin Phys.Reader

def RecordedEdge (x : Cabinet F) (C : Matrix (Fin n) (Fin n) F)
    (root : Fin n → Fin n) (s : Fin n → ℤ) (k : ℕ) (j : Fin n)
    (A : Tagged F (Fin n) (Fin p)) (y : Recovery.Labels.Name (Recovery.Book F)) (R : Region) :=
  ∃ d Q β B u, NR53.Branched.Rescan.Period.Extract x C root s k j d (forget A) Q β B u ∧
    (∀ i ∈ cell x k j, outside x k i = stretch d.price j (lengthAt (x.2 j.val) k : ℤ) i) ∧
    Parallel (Spin.installed Q d.price (wall d (cell x k j)) j (vector j d (cell x k j)))
      (forget A) ∧
    A ∅ 0 0 1 1 ∧
    (∀ t : ℕ, 0 < t → Realizes (stretch d.price j (t:ℤ)) s (forget A) (stars F j (cell x k j))) ∧
    ∀ t : ℤ, Pages y R A j (cell x k j) (stretch d.price j t) s

set_option maxHeartbeats 1000000 in
theorem Verified.recorded_edge (q : Verified x C root s) (c : Cut x D d j)
    (badge : Labelled x s α v d j A)
    (a₀ : Pages y R A j (cell x d j) (outside x d) s) :
    RecordedEdge x C root s d j A y R := by
  obtain ⟨_,u,_,a,f⟩ := q.branch c.held
  have g := Badge.shelf badge
  have yes := g
  have pos := length_pos (q.heights j) c.edge
  cases g with
  | flat _ _ e _ =>
    rw [length_past x j,e _ c.held] at pos
    omega
  | @high _ _ _ _ _ B t _ _ z e m w v₀ low _ r =>
    have len : lengthAt (x.2 j.val) d = t := (length_past x j _).trans (e _ c.held)
    obtain ⟨u',h⟩ := a.opened w v₀
    have a₁ := joined (a:=B.pin) (S:=centers B.pin (cell x d j)) (T:=B.parts) q.odd
      (fun i l => printed_shelf q.pairs q.odd (low i l) (h.trees _ l) (f.previous w v₀ e m l))
      (fun i l => (low i l).real q.odd)
    rw [Phys.Reader.cells v₀] at a₁
    obtain ⟨β,Q,E,zone,res,b,h₀,y₀⟩ := a₁
    have t₀ : 0 < (t:ℤ) := by exact_mod_cast z
    have u₀ := earlier_span q.odd (wall_law v₀) (approved v₀) t₀
      b.good.sound (relation b zone h₀ v₀) (r _ z)
    refine ⟨B,Q,β,E,u,⟨c.held,w,v₀,fun i l => inside_price l _ (e i l) (m i l),
      by rw [len];exact e,yes,a,zone,res,b,h₀,
      installed_valid q.odd (wall_law v₀) (approved v₀) b.good.sound u₀ (by decide),
      local_sample h v₀ y₀ c.held⟩,by rw [len];exact m,transferred b zone h₀ v₀,
      Badge.empty badge,r,?_⟩
    intro l
    apply a₀.adapt
    refine ⟨(t:ℤ)-l,fun i o h => ?_⟩
    simp only [m i o,stretch,ite_eq_right h.symm]
    omega

end

/-! Install a collection of distinct virtual cut roots at once. Their archived pages are charged in pairwise disjoint subregions. -/
section
variable {V : Type} [Fintype V] {j : V → Fin n} {k : V → ℕ}

structure CutRegister (x : Cabinet F) (C : Matrix (Fin n) (Fin n) F)
    (root : Fin n → Fin n) (s : Fin n → ℤ) (r p D H : ℕ) (l : IndexStack F)
    (j : V → Fin n) (k : V → ℕ) (α : Fin n → Fin p → Prop)
    (R : Region) (v : V → R.H) (A : V → Tagged F (Fin n) (Fin p)) : Prop where
  mass : R.m = 2*r+1
  scale : n+1 ≤ R.N ∧ R.N ≤ 12*(n+1)
  apart : ∀ i b, i ≠ b → Disjoint (R.S (v i)) (R.S (v b))
  valid : ∀ i, (R.S i).Nonempty
  records : ∀ i, Labelled x s α (IndexStack.memory l (small n r) s) (k i) (j i) (A i)
  issued : ∀ i, RecordedEdge x C root s (k i) (j i) (A i)
    (address r p x l (tables n r D H x) (j i).val) (R.atNode (v i))

set_option maxHeartbeats 1100000 in
theorem Verified.register (q : Verified x C root s) (height : r = x.1.1.1.1.1.2)
    (size : r ≤ n) (color : Front.paint n x.1.1 = s) (w : IndexStack.Kept α x f l)
    (dead : ∀ i : Fin n, f i → Level.depth x i.val = 0) (h : 0 < H)
    (inj : Function.Injective j) (cuts : ∀ i, Virtual r H x D (k i) (j i)) :
    ∃ (R : Region) (v : V → R.H), ∃ A, CutRegister x C root s r p D H l j k α R v A := by
  have read := w.slots
  have lim := w.size
  rw [← height,color] at read
  rw [← height] at lim
  choose A a using fun i =>
    q.read_badge (α:=α) (v:=IndexStack.memory l (small n r) s) (cuts i).1.held (cuts i).1.edge color IndexStack.flexible read dead
  choose Y u using fun i => witness (Badge.item (a i)) (virtual_wide q (cuts i) h)
  have sep (i b : V) (ne : i ≠ b) := q.separate_cuts (cuts i).1 (cuts b).1 (fun e => ne (inj e))
  obtain ⟨R,v,z⟩ := common_book (j:=j) (π:=fun i => outside x (k i)) (A:=A)
    (L:=fun i => cell x (k i) (j i)) (t:=fun i => (past x (k i) (j i)).2.1)
    (Y:=Y) u sep lim
  refine ⟨R,v,A,by rw [z.mass,massOf,small_card size],z.scale,z.apart,z.valid,a,?_⟩
  intro i
  rw [real_address l q (cuts i).1 size]
  exact q.recorded_edge (cuts i).1 (a i) (z.pages i)

end

end NR53.Branched.Rescan.Period
