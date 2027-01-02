import NR15.Root.MdWorld
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Court
open NR53 NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred.Ledger
open NR53.Phys NR53.Repair NR53.Repair.Actual NR53.Postorder
open Matrix Finset NR15.Compact NR15.Root.Slice NR15.Run
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b a M t u k q r : ℕ} {L : Set (Fin n)}
  {K : Matrix (Fin (span n)) (Fin (span n)) F}
  {G : Matrix (Fin n) (Fin n) F} {i j : Fin n} {x y : Fin (span n)}
  {V : Grid F} {m B R b₀ : Mem Bool}
  {κ : Replace.Packet F} {μ : Fin n → Prop}
  {D : Postorder.Split.Table} {p₀ : Mem ℕ}
  {ι : Type*} {S : ι → ℝ} {δ : ℝ}
local notation "dark" => Bands.colors n b₀
local notation "lit" => Bands.colors (span n) B
local notation "orig" => original n


open NR53.Wedge.Spin NR53.Wedge.Spin.Deferred
open NR53.Wedge.Spin.Deferred.Circuit NR53.Wedge.Spin.Crop
open NR53.Skew NR53.Repair.Actual.Forest NR53.Repair.Actual.Retie
variable {X : Set (Fin n)} {Z Y : Matrix (Fin n) (Fin n) F}
  {A : Form F (Fin n → F)}
  {P : (Fin n → F) →ₗ[F] (Fin n → F)}
  {R₁ : Form F (Fin (span n) → F)}
  {U : Circuit.Part F (Fin (span n))}
  {O : Set (Fin (span n))}
  {I : Type} [Fintype I] {β : Base I n} {D₀ : I → Act F n} {ls : List I}
  {E : I → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
local notation "emb" => (Function.Embedding.refl (Fin n))

open NR53.Wedge.Spin.Deferred.Nested
open NR53.Wedge.Spin.Deferred.Ledger
open NR53.Branched
open NR15.Root.Carve

variable [NeZero n]
local instance nonempty_world : NeZero (span n) := ⟨by unfold span;have := NeZero.ne n;omega⟩
variable [DecidableEq I] {θ : Fin n → Fin n} {π : Fin n → ℤ} {Γ : I → Upper (Fin n)}
  {Q₀ : I → FamilyOut F (Fin n)} {s σ : Fin n → Bool} {a₀ : Desk F} {board : Flip.Board F}
  {W : Matrix (Fin n) (Fin n) F}
local notation "pre" => beforeEntry β D₀ ls (Function.Embedding.refl (Fin n))
local notation "back" => fun H => contactForm (Base.sockets β) β E D₀ ls (Pad (Function.Embedding.refl (Fin n)) H)

theorem old_inner (z : Saved β θ π Γ E Q₀)
    (t : CutList ls) (fr : Frozen β E W P) :
    Spin.physical (firstStep E ls).contact = embed (band β.area W) := by
  ext x y
  change (Part.series (player (original n) E) ls).contact.val (axis F x) (axis F y) = _
  by_cases v : ∃ g, x ∈ footprintAt β g
  · obtain ⟨g,i,w,rfl⟩ := v
    rw [(Quiet.active z.quiet (apart β) t.nodup (t.all g) (here w)).2]
    by_cases u : y ∈ footprintAt β g
    · obtain ⟨j,a,rfl⟩ := u
      change (form (E g)).val (Crop.take F (original n) (axis F (original n i)))
        (Crop.take F (original n) (axis F (original n j))) = _
      rw [take_axis,take_axis,embed_in,Carve.band,Matrix.of_apply,
        ite_eq_left (show included β.area i j from ⟨g,w,a⟩),fr.contact g i w j a]
    rw [Form.skew,(z.quiet g).off y u,LinearMap.zero_apply,neg_zero]
    by_cases h : y ∈ Set.range (original n)
    · obtain ⟨j,rfl⟩ := h
      have d : ¬included β.area i j := by
        rintro ⟨g',w',a⟩
        by_cases c : g=g'
        · subst g';exact u (here a)
        exact Set.disjoint_left.mp (β.apart _ _ c) w w'
      rw [embed_in,Carve.band,Matrix.of_apply,ite_eq_right d]
    rw [embed_right (off h)]
  push Not at v
  rw [(Quiet.idle_axis z.quiet (l:=ls) (fun g _ => v g)).2,LinearMap.zero_apply]
  by_cases h : x ∈ Set.range (original n)
  · obtain ⟨i,rfl⟩ := h
    by_cases c : y ∈ Set.range (original n)
    · obtain ⟨j,rfl⟩ := c
      have d : ¬included β.area i j := fun ⟨g,w,_⟩ => v g (here w)
      rw [embed_in,Carve.band,Matrix.of_apply,ite_eq_right d]
    rw [embed_right (off c)]
  rw [embed_left (off h)]

theorem charged (z : Saved β θ π Γ E Q₀)
    (t : CutList ls) (fr : Frozen β E W P) (A : Form F (Fin n → F)) :
    Spin.physical ((back) A) = embed (band β.area W) +
      Repair.transport (broad (dual P)) (Spin.physical ((pre) A)) := by
  change Spin.physical (contactForm β.sockets β E D₀ ls (Pad emb A)) = _
  rw [← before_eq,Part.add,physical_sum,physical_pull,z.effective t fr,
    broad_dual,old_inner z t fr]

theorem equation (z : Saved β θ π Γ E Q₀)
    (t : CutList ls) (fr : Frozen β E W P)
    (v : ∀ g, β.legal g (D₀ g)) (d : Block X Z)
    (u : ∀ g, Disjoint (β.area g) X)
    (A : Form F (Fin n → F)) (G : Matrix (Fin n) (Fin n) F) :
    embed (Repair.transport G (band β.area W)) +
      Repair.transport (broad (G * dual P)) (Spin.physical ((pre) (A.pull (primal Z)))) =
      Repair.transport (broad (G*Z)) (Spin.physical ((back) A)) := by
  have i := isolate β.sockets z.off v
  have p := congrArg (Repair.transport (broad G))
    (contact_shift (ls:=ls) i d u A)
  rw [transport_comp,← broad_mul] at p
  rw [← p,charged z t fr,transport_sum,transport_comp,← broad_mul,embed_transport]

def withGrid (a : Desk F) (V : Grid F) : Desk F :=
  ((a.1.1,a.1.2.1,a.1.2.2.1,a.1.2.2.2.1,V),a.2)

theorem new_closing (p : Closing a₀ emb β D₀ k σ A)
    (r : Flip.Encodes (n,a₀.1.2.2.2.1,V) Z σ)
    (e : Spin.physical (A.pull P) = Z) :
    Closing (withGrid a₀ V) emb β D₀ k σ (A.pull P) := by
  refine ⟨p.stored,p.valid,p.routed,p.color,p.reach,?_,p.owned,p.applies⟩
  change Flip.Encodes (a₀.1.2.2.1,a₀.1.2.2.2.1,V) _ _
  rw [e,p.board.size]
  exact r

variable {μ₀ : ℕ → Prop}

theorem active_closing (p : Closing a₀ emb β D₀ k σ A)
    (r : Raw n σ κ D p₀)
    (f : Match.Lined σ (through κ μ₀ (Spin.physical A) κ.1) V) :
    Closing (withGrid a₀ V) emb β D₀ k σ (A.pull (primal (Filtered.chain (Reel.step n κ) μ₀ κ.1)⁻¹)) := by
  refine new_closing (Z:=through κ μ₀ (Spin.physical A) κ.1) p ?_ ?_
  · exact ⟨rfl,p.board.color,f,Slice.through_alt p.board.alt _ _ _,
      Thin.through_graded r p.board.alt p.board.graded _ le_rfl⟩
  rw [physical_pull,image]
  rfl

def merge (n : ℕ) (B R : Mem Bool) (V T : Grid F) : Flip.Board F :=
  (span n,B,tabRows (span n) B fun i j =>
    (if i<n then if R i then if j<n then V i j else 0 else 0 else 0) + T i j)

theorem merge_lined (p : ∀ i ∈ X, b₀ i.val = B i.val)
    (u : ∀ i ∈ X, R i.val = true)
    (a : Inside X Z)
    (r : Match.Lined (dark) Z V)
    (T : Grid F) (f : Match.Lined (lit) K T)
    (e : ∀ i : Fin n, R i.val = true → i ∈ X) :
    Match.Lined (lit) (embed Z + K) (merge n B R V T).2.2 := by
  intro x y h
  change B x.val = true at h
  dsimp only [merge]
  rw [tabRows_eq _ h y,Matrix.add_apply,f _ _ h]
  apply congrArg (· + K x y)
  by_cases d : x.val < n
  · rw [ite_eq_left d]
    let i : Fin n := ⟨_,d⟩
    by_cases g : y.val < n
    · let j : Fin n := ⟨_,g⟩
      rw [ite_eq_left g,show embed Z x y = Z i j from embed_in Z i j]
      by_cases m : i ∈ X
      · rw [ite_eq_left (show R x.val = true from u _ m)]
        exact r i j ((p i m).trans h)
      rw [ite_eq_right (mt (e i) m),a.left m]
    rw [ite_eq_right g,embed_right (le_of_not_gt g)]
    split <;> rfl
  rw [ite_eq_right d,embed_left (le_of_not_gt d)]



open NR15.Filtered NR53.Repair.Actual.Forest
open NR15.Reel

def aligns (χ : Fin n → Bool) (G : Matrix (Fin n) (Fin n) F) :=
  ∀ i j, G i j ≠ 0 → χ i = χ j

theorem aligns.identity : aligns σ (1 : Matrix (Fin n) (Fin n) F) := by
  intro i j c
  by_cases e : i=j
  · exact congrArg σ e
  exact (c (by simp [e])).elim

theorem aligns.mul (a : aligns σ G) (b : aligns σ Z) : aligns σ (G*Z) := by
  intro i j f
  obtain ⟨k,u,v⟩ := mul_trace f
  exact (a i k u).trans (b k j v)

theorem aligns.aligned (a : aligns σ G) (v : Graded Z σ Bool.not) :
    Graded (Repair.transport G Z) σ Bool.not := by
  intro i j c
  obtain ⟨k,l,u,d,f⟩ := transport_trace c
  rw [a i k u,a j l d]
  exact v k l f

theorem aligns.broaden {χ : Fin (span n) → Bool} (a : aligns σ G)
    (v : Block X G) (w : ∀ i ∈ X, σ i = χ (original n i)) :
    aligns χ (broad G) := by
  intro x y h
  by_cases e : x=y
  · rw [e]
  by_cases t : x ∈ Set.range (original n)
  · obtain ⟨i,rfl⟩ := t
    by_cases p : y ∈ Set.range (original n)
    · obtain ⟨j,rfl⟩ := p
      rw [broad_in] at h
      obtain ⟨f,g⟩ := (v.side h).resolve_left (mt (congrArg (original n)) e)
      exact (w _ f).symm.trans ((a i j h).trans (w _ g))
    exact (h (cross (off p))).elim
  exact (h (by rw [broad_out (off t),ite_eq_right e])).elim

theorem align_filtered (r : Raw n σ κ D p₀) (pick : ℕ → Prop) (w : k ≤ κ.1) :
    aligns σ (Filtered.chain (Reel.step n κ) pick k) ∧
    aligns σ (Filtered.chain (Reel.step n κ) pick k)⁻¹ := by
  induction k with
  | zero =>
    rw [Filtered.empty,inv_one]
    exact ⟨.identity,.identity⟩
  | succ t ih =>
    have h := ih (Nat.le_of_succ_le w)
    by_cases y : pick t
    · have e (x : Fin n → F) (p : ∀ i, x i ≠ 0 → σ i = σ (Old.pin n κ t)) :
          aligns σ (changeAt (Old.pin n κ t) x) := by
        intro i j a
        by_cases f : i=j
        · rw [f]
        rw [changeAt,Matrix.add_apply,Matrix.one_apply,ite_eq_right f,zero_add,Matrix.vecMulVec_apply] at a
        by_cases b : j = Old.pin n κ t
        · rw [b];exact p i (left_ne_zero_of_mul a)
        exact ((right_ne_zero_of_mul a) (Pi.single_eq_of_ne b _)).elim
      rw [taken y,Matrix.mul_inv_rev,Reel.step,invert_change (r.proper w).diag]
      exact ⟨h.1.mul (e _ (r.proper w).color),(e _ (fun i a =>
        (r.proper w).color i (by simpa using a))).mul h.2⟩
    rw [skipped y]
    exact h

theorem target (u : Block X G)
    (m : ∀ i : Fin n, R i.val = true ↔ i ∈ X)
    (c : ∀ i ∈ X, b₀ i.val = B i.val)
    (b : Compact.Size B (span n) ≤ 5 * Compact.Size b₀ n) :
    Target X G b₀ B R := by
  refine ⟨m,c,?_,fun _ d _ => (u.outer (.inl d)).trans (Matrix.one_apply ..),b⟩
  intro i hi j hj
  rw [u.outer (.inr hj),Matrix.one_apply,ite_eq_right (show i ≠ j from fun e => hj (e ▸ hi))]

theorem encodes (e : Target X G b₀ B R) (a : Inside X Z)
    (r : Match.Lined (dark) Z V)
    (T : Grid F) (f : Match.Lined (lit) K T)
    (c : Alt (embed Z + K)) (p : Graded (embed Z + K) (lit) Bool.not) :
    Flip.Encodes (merge n B R V T) (embed Z + K) (lit) :=
  ⟨rfl,fun _ => rfl,merge_lined e.move (fun i h => (e.home i).mpr h) a r _ f
    (fun i => (e.home i).mp),c,p⟩

theorem paid_merge (a : ι → (ℕ × Mem Bool × Mem Bool) × Grid F × Grid F)
    (h : Budget S)
    (ex : ∀ i, Match.Room (span (a i).1.1) (Compact.Size (a i).1.2.1 (span (a i).1.1)) (S i)) :
    Paid F a (fun i => merge (a i).1.1 (a i).1.2.1 (a i).1.2.2 (a i).2.1 (a i).2.2) S := by
  have g := Paid.input (F:=F) (a:=a) (T:=S)
  have v := g.fst.fst.seq ((show Fixed F (fun n : ℕ => span n) from by circuit).paid _ h)
  have u : Fixed F (fun x : ((((ℕ × Mem Bool) × Grid F × Grid F) × ℕ) × ℕ) =>
      (if x.1.2 < x.1.1.1.1 then if x.1.1.1.2 x.1.2 then
         if x.2 < x.1.1.1.1 then x.1.1.2.1 x.1.2 x.2 else 0 else 0 else 0) +
        x.1.1.2.2 x.1.2 x.2) := by circuit
  exact v.pair (g.fst.snd.fst.pair
    ((v.pair (g.fst.snd.fst.pair ((g.fst.fst.pair g.fst.snd.snd).pair g.snd))).seq
      (paid_rows u _ h ex)))

end NR15.Root.Court
