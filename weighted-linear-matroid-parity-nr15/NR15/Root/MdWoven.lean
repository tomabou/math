import NR15.Root.MdTrail
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Migrate
open NR15.Laurel

open NR53 NR53.Wedge NR53.Wedge.Spin NR53.Branched NR53.Branched.Refill NR53.Repair.Actual
open NR15.Cedar NR15.Vote
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l t b o : ℕ} [NeZero n]
  {x y : Refill.File F} {i j a : Fin n} {c : F}
  {θ : Bool} {α : Spin.Structure (Fin n)} {π p s : Fin n → ℤ}
  {P : FamilyOut F (Fin n)} {A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {H : Form F (Fin n → F)} {σ : Spin.Session F (Fin n)}
  {Z Δ : Set (Fin n)} {I : Set ℕ} {u v : Mem F}

open NR53.Replace.Adaptive
local notation "same" => Function.Embedding.refl (Fin n)

variable {f : ℕ → ℕ}

theorem Trail.pad (r : Run y y σ) (h : Trail x y σ Z k t)
    (b : t ≤ l) (p : l ≤ y.count)
    (w : ∀ o, t ≤ o → o < l → Disjoint (arm n y o) Z) : Trail x y σ Z k l := by
  induction l, b using Nat.le_induction with
  | base => exact h
  | succ l q g =>
    exact (g (Nat.le_of_succ_le p) (fun i e a => w _ e (by omega))).right
      p r (w l q (Nat.lt_succ_self _))

theorem weave (r : Run y y σ)
    (u : ∀ j < x.count, Law n x j)
    (h : ∀ i ∈ Z, x.table.2 i.val = y.table.2 i.val)
    (h₁ : k ≤ x.count) (h₂ : t ≤ y.count)
    (w : ∀ i < k, ¬Disjoint (arm n x i) Z →
      f i < t ∧ arm n x i ⊆ Z ∧ Aligned n x y i (f i))
    (d : ∀ j < t, ¬Disjoint (arm n y j) Z → ∃ i < k, ¬Disjoint (arm n x i) Z ∧ f i = j)
    (p : ∀ i j, i < j → j < k → ¬Disjoint (arm n x i) Z → ¬Disjoint (arm n x j) Z →
      f i < f j) : Trail x y σ Z k t := by
  induction k generalizing t with
  | zero =>
    apply Trail.pad r (Trail.start h) (Nat.zero_le _) h₂
    intro o q l
    by_contra a
    obtain ⟨i,c,_⟩ := d _ l a
    exact Nat.not_lt_zero i c
  | succ k ih =>
    have a : k < x.count := h₁
    have q (i j) (e : i < j) (l : j < k) := p i j e (by omega)
    by_cases m : Disjoint (arm n x k) Z
    · refine (ih a.le h₂ (fun i l => w _ (by omega)) ?_ q).left a (u _ a) m
      intro j l b
      obtain ⟨i,c,v,g⟩ := d _ l b
      have e : i ≠ k := fun e => v (e.symm ▸ m)
      exact ⟨i,by omega,v,g⟩
    obtain ⟨lt,sub,b⟩ := w _ (Nat.lt_succ_self k) m
    have mono (i) (c : i < k) (v : ¬Disjoint (arm n x i) Z) :=
      p i k c (Nat.lt_succ_self k) v m
    have j : Trail x y σ Z k (f k) := by
      refine ih a.le (lt.le.trans h₂) (fun i l v =>
        ⟨mono i l v,(w i (by omega) v).2⟩) ?_ q
      intro j h v
      obtain ⟨i,c,e,rfl⟩ := d j (h.trans lt) v
      have z : i ≠ k := fun g => h.ne (congrArg f g)
      exact ⟨i,by omega,e,rfl⟩
    refine Trail.pad r (j.both a (lt.trans_le h₂) r (u k a) sub b) lt h₂ ?_
    intro o g l
    by_contra e
    obtain ⟨i,c,v,rfl⟩ := d o l e
    rcases (Nat.le_of_lt_succ c).eq_or_lt with rfl|lt
    · omega
    have := mono i lt v
    omega

structure Patch (x y : Refill.File F) (σ : Spin.Session F (Fin n))
    (k t : ℕ) : Prop where
  area : arm n x k = arm n y t
  time : (x.flags k).2.2.2.1 = (y.flags t).2.2.2.1
  base : (x.flags k).2.2.1 = (y.flags t).2.2.1
  price : ∀ i ∈ arm n x k, x.table.2 i.val = y.table.2 i.val
  ask : Returns x σ k t

structure Link (x y : Refill.File F) (n : ℕ) [NeZero n] (f : ℕ → ℕ) (I : Set ℕ) : Prop where
  first : ∀ k ∈ I, k < x.count
  last : ∀ k ∈ I, f k < y.count
  kept : ∀ k ∈ I, ∀ i < k, ¬Disjoint (arm n x i) (arm n x k) → i ∈ I ∧ f i < f k
  order : ∀ k ∈ I, ∀ i l, i < l → l < k →
    ¬Disjoint (arm n x i) (arm n x k) → ¬Disjoint (arm n x l) (arm n x k) → f i < f l
  all : ∀ k ∈ I, ∀ j < f k, ¬Disjoint (arm n y j) (arm n x k) →
    ∃ i < k, ¬Disjoint (arm n x i) (arm n x k) ∧ f i = j

def NestedFile (n : ℕ) [NeZero n] (x : Refill.File F) :=
  ∀ i k, i < k → k < x.count → ¬Disjoint (arm n x i) (arm n x k) →
    arm n x i ⊆ arm n x k

theorem Link.result (j : Link x y n f I) (r : Run y y σ)
    (u : ∀ j < x.count, Law n x j) (x₀ : NestedFile n x)
    (m : ∀ i, σ.charge 0 i = y.table.2 i.val)
    (v : ∀ k ∈ I, Wins x n k ∧ Narrow x n k)
    (h : ∀ k ∈ I, Patch x y σ k (f k)) :
    ∀ k ∈ I, Aligned n x y k (f k) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro t
    have z := h k t
    have b := j.first _ t
    have d := j.last _ t
    apply progress r b d _ (u _ b) z.area z.time z.base (fun i _ => m i) (v k t) z.ask
    have s := fun i b => j.kept k t i b
    refine weave (f:=f) r u z.price b.le d.le ?_ (j.all _ t) ?_
    · intro i a p
      exact ⟨(s i a p).2,x₀ _ _ a b p,ih _ a (s i a p).1⟩
    intro i l g w e h
    exact j.order k t i l g w e h

open NR15.Root.Weave NR53.Wedge.Spin.Deferred
open NR53.Wedge.Spin.Deferred.Ledger.Masks
variable {γ : Upper (Fin n)} {ρ : Fin n → Fin n} {χ : Fin n → Bool}
  {t₀ : Script} {R : Grid F}

structure Complete (n : ℕ) [NeZero n] (x : Refill.File F) : Prop where
  law : ∀ j < x.count, Law n x j
  nested : ∀ b k, b ≤ k → k < x.count → ∀ i ∈ arm n x b, i ∈ arm n x k → arm n x b ⊆ arm n x k
  win : ∀ j < x.count, Wins x n j ∧ Narrow x n j
  rated : Vote.Rated x n

theorem complete (q : Upper.Kept (Refill.tag x n).Known true 0 γ ρ π p s P A)
    (w : x.count = γ.nodes) (m : ∀ i ∈ γ.zone, x.table.2 i.val = π i)
    (u : Vote.Rated x n) : Complete n x := by
  refine ⟨fun j h => NR15.Root.Labels.laws q.taped (by intro i y;omega) (fun i d => (m i d).symm)
          (Nat.zero_le _) (by simpa only [Nat.zero_add,← w] using h),?_,?_,u⟩
  · intro b k e z i l y
    have span := q.taped.span
    rw [zero_add,← w] at span
    exact (span.nested b k (Nat.zero_le _) e z).resolve_right (fun d => d i l y)
  intro k h
  exact (NR15.Root.Labels.supplied q w m u ∅).2.2 k ⟨h,fun _ _ a => a⟩

theorem Complete.nests (q : Complete n x) : NestedFile n x := by
  intro i k h b t
  obtain ⟨j,e,f⟩ := Set.not_disjoint_iff.mp t
  exact q.nested _ _ h.le b j e f

theorem scripted (z : Complete n y)
    (h : y.tape = t₀.refreshed n R) : Run y y (t₀.session n R) := by
  have e : y.count = t₀.count := congrArg Prod.fst h
  have u (k) (m : k < y.count) :
      y.flags k = ((t₀.session n R).address k,(fun _ => 0),t₀.target k,t₀.duration k,
        masks t₀.1 k) := by
    change y.tape.2.1.2 k = _
    rw [h]
    exact Script.flags (m.trans_eq e)
  refine ⟨e.symm,rfl,fun _ => rfl,rfl,z.law,z.law,z.nested,z.rated,?_,?_,
    fun _ _ => rfl,?_,fun _ _ => rfl,?_,?_⟩
  · intro k d;rw [u _ d]
  · intro k d i
    change y.tape.2.2 k i.val = _
    rw [h,Script.refreshed]
    exact rectangle_in (fun k i => Replace.unit F ((t₀.session n R).address k) i - ((t₀.session n R).result.1.1 k).2 i) (d.trans_eq e) i.isLt
  · intro k d i
    change masks t₀.1 k i.val = true ↔ (y.flags k).2.2.2.2 i.val = true
    rw [u _ d]
  · intro k d;rw [u _ d];rfl
  intro k d;rw [u _ d];rfl

end NR15.Root.Migrate
