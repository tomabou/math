import NR53.InitLabPeriodResilient
import NR53.InitLabPeriodIssuedBands
import NR53.StreakChain
import NR53.InitLabPeriodCap
import NR53.PeelSlip
import NR53.BalanceArchive
import NR53.InitLabPeriodTall

/-! At any positive printed record the remaining distance either pays for the whole record or the row bound holds there and below. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
section
open Finset Front Phys Skew Skew.Hubs Wedge Phys.Reader Wedge.Recover
open scoped Classical
variable {F G U : Type} [Field F] [DecidableEq F] {n m H d t N : ℕ}
  {i j a k : Fin n} {L K : Set (Fin n)} {s p π r : Fin n → ℤ}
  {u g z z' : Fin n → Pile F} {B : Plate F n} {P : FamilyOut F (Fin n)}
  {γ : Fin n → Bool} {root : Fin n → Fin n} {c : Stock F} {t₁ : Palette n m}
  {A : Tagged F (Fin n) (Fin m)} {α : Fin n → Fin m → Prop}
  {μ ρ : Fin n → ℕ} {σ τ : Fin n → Set (Fin n) → Prop}
  {x y : Cabinet F}
variable [Fintype U] {D₀ : Family F (Fin n) U} {R : Hubs D₀ G}
  {S : Set G} {pieces : G → FamilyOut F (Fin n)}
variable {π' : Fin n → ℤ} {M : Set (Fin n)}
open Ordinary Recovery.Extract Substitute.Pool
variable {r₀ : ℕ} {q : Selection r₀} {ℓ : Layout m q n} {b : Addr}
  {u₀ : Mem ℕ} {y₀ : Tableau F} {D : ℕ}
open Packing Tables Phys.Bands.Level Matrix
variable {l : IndexStack F} {a₀ : Tables} {C : Matrix (Fin n) (Fin n) F}
  {f : Fin n → Prop} {I : Type*} {T₀ : I → ℝ}
variable {old : Cabinet F} {z₀ : Depot F} {stepCount : ℕ}
open Phys.Bands
variable {h₀ : ℕ} {len : Mem ℕ}
namespace Bound

def ShelvesBelow (c : Stock F) (γ : Fin n → Bool) (H : ℕ) (u : Fin n → Pile F)
    (j : Fin n) (L : Set (Fin n)) :=
  (∀ i ∈ L, c.virtual i.val ≠ true) ∧ Covered γ H u L j

structure Mesh (c : Stock F) (γ : Fin n → Bool) (H d : ℕ)
    (u : Fin n → Pile F) (j : Fin n) (L : Set (Fin n)) : Prop where
  priority : Tier 0 γ u L j
  check : ShelvesBelow c γ H u j L ∨
    (Fenced (reducing n c) (Tile c γ H) u L j ∧
     Fenced (reducing n c) (Enough c γ H u) u L j ∧ ∀ i ∈ L, above (u i) (reducing n c i) ≤ d)

theorem travel_path {v w : Pile F} (q : Pile.Same w (Pile.pop v)) (b₁ : t < v.2.1) :
    above v t = v.1 + above w t := by
  have l₁ : w.2.1 = v.2.1 - 1 := q.height
  rw [above,above,show v.2.1-t = (w.2.1-t)+1 by omega,path_pop,
    path_same q (show w.2.1-t ≤ w.2.1+1 by omega)]

theorem head_budget {v : Pile F} (b₁ : t < v.2.1) (g₁ : above v t ≤ d) : v.1 ≤ d := by
  rw [travel_path (Pile.Same.refl _) b₁] at g₁
  omega

namespace Mesh
variable (q₁₀ : Mesh c γ H d u j L)
include q₁₀

theorem test (h : 0 < (u j).2.1) :
    ((∀ i ∈ L, c.virtual i.val ≠ true) ∧ Covered γ H u L j) ∨
    ((∀ i ∈ L, reducing n c i < (u i).2.1) ∧
     Fenced (reducing n c) (Tile c γ H) u L j ∧
     Fenced (reducing n c) (Enough c γ H u) u L j ∧ ∀ i ∈ L, above (u i) (reducing n c i) ≤ d) := by
  rcases q₁₀.check with a₁|a₁
  · exact .inl a₁
  rcases a₁.1.splitAt with ⟨w,low|high⟩|b₁
  · have z₁ := (a₁.2.1.splitAt.resolve_right
      (fun y => (y.1 _ q₁₀.priority.here).ne (w _ q₁₀.priority.here))).2
    exact .inl ⟨low.1,z₁.get low.1 w⟩
  · obtain ⟨a,b⟩ := high.2 j q₁₀.priority.here
    have e := w _ q₁₀.priority.here
    rw [reducing,b,ite_eq_left a,Nat.sub_self] at e
    exact (h.ne e).elim
  exact .inr ⟨b₁.1,a₁⟩

theorem current (h : 0 < (u j).2.1) :
    (∀ i ∈ L, c.virtual i.val = true → ¬TwoAxes L) ∧
    (d < (u j).1 → Bequest γ H j L) := by
  rcases q₁₀.test h with ⟨p₁,y⟩|⟨e,f₁,_,q₁⟩
  · exact ⟨fun i m v => (p₁ _ m v).elim,fun _ => y.current⟩
  exact ⟨fun _ m v => (tile_at f₁ q₁₀.priority m v).1,fun d₀ =>
    (d₀.not_ge (head_budget (e _ q₁₀.priority.here) (q₁ _ q₁₀.priority.here))).elim⟩

theorem down (a₁ : B.Points u L) (v : B.Inside s j L P)
    (l : ∀ i ∈ L, (u i).1 = t) (z₁ : k ∈ centers B.pin L) :
    Mesh c γ H (d-t) B.old k (B.cell k) := by
  obtain ⟨ord,_⟩ := q₁₀.priority.at_child a₁ v z₁
  refine ⟨ord,?_⟩
  rcases q₁₀.test (a₁.exists_at _ q₁₀.priority.here) with ⟨p₁,y⟩|⟨e,f₁,g₁,q₁⟩
  · exact .inl ⟨fun i m => p₁ _ (v.subset _ z₁ m),y.down a₁ v z₁⟩
  refine .inr ⟨f₁.previous (e _ q₁₀.priority.here) q₁₀.priority.here a₁ v z₁,?_,?_⟩
  · have g := g₁.previous (e _ q₁₀.priority.here) q₁₀.priority.here a₁ v z₁
    refine Fenced_enough g ?_
    intro i m r₀ k v₀
    have y := g.sealed m
    rw [reducing,ite_eq_right r₀,Nat.sub_zero] at y
    exact ((a₁.from_old _ (v.subset _ z₁ m)).cells k (v₀.trans_le y)).symm
  intro i m
  have r₁ := v.subset _ z₁ m
  have y := q₁ i r₁
  rw [travel_path (a₁.from_old _ r₁) (e _ r₁),l _ r₁] at y
  omega

end Mesh

end Bound
end

/-! A path in the reverse postorder list subtracts one positive branch length per incident record. Skipping disjoint domains preserves its complete logical profile. -/
section
open Finset Phys Phys.Reader Phys.Reader.Collect Phys.Roll Wedge Wedge.Spin Wedge.Spin.Fold
open Front
open scoped Classical
variable {F : Type} [Field F] {n H D d : ℕ} {z : Layer F}
  {b : Bands.Stamp n} {i : Fin n} {γ : Fin n → Bool} {lit : Mem Bool}
  {stack₀ stack₁ : List (Bands.Stamp n)}
  {xs ys : List (Slip F (Fin n))} {κ τ : Replace.Packet F} {L : Set (Fin n)}
open Matrix Skew
variable [DecidableEq F] {S : Set (Fin n)} {j k : Fin n} {t : ℕ}
  {T : Fin n → FamilyOut F (Fin n)} {B B' : Plate F n}
  {a : Fin n → Fin n} {s p π : Fin n → ℤ} {u g : Fin n → Pile F}
  {P : FamilyOut F (Fin n)} {b₀ b₁ b₂ : Replace.Packet F}
variable {c : Stock F} {J : Set (Fin n)} {e r : ℕ} {v w : Slip F (Fin n)}
namespace Bound

def debit (i : Fin n) (v : Slip F (Fin n)) :=
  if i ∈ v.domain then v.width.toNat else 0

def expense (i : Fin n) : List (Slip F (Fin n)) → ℕ
  | [] => 0
  | v::xs => debit i v + expense i xs

def Admissible (lit : Mem Bool) (γ : Fin n → Bool) (H d : ℕ) (i : Fin n)
    (v : Slip F (Fin n)) :=
  i ∈ v.domain → v.center ∈ v.domain ∧ 0 < v.width ∧
    (lit i.val = true → ¬TwoAxes v.domain) ∧
    (d < v.width.toNat → Bequest γ H v.center v.domain)

def Policy (lit : Mem Bool) (γ : Fin n → Bool) (H : ℕ) (i : Fin n) :
    ℕ → List (Slip F (Fin n)) → Prop
  | _, [] => True
  | d, v::xs => Admissible lit γ H d i v ∧ Policy lit γ H i (d-debit i v) xs

theorem expense_append (i : Fin n) (xs ys : List (Slip F (Fin n))) :
    expense i (xs++ys) = expense i xs + expense i ys := by
  induction xs with
  | nil => simp [expense]
  | cons v xs ih => rw [List.cons_append,expense,expense,ih,Nat.add_assoc]

theorem Policy.join (a₁ : Policy lit γ H i d xs)
    (b₁ : Policy lit γ H i (d-expense i xs) ys) : Policy lit γ H i d (xs++ys) := by
  induction xs generalizing d with
  | nil => simpa only [List.nil_append,expense,Nat.sub_zero] using b₁
  | cons v xs ih =>
    rw [Policy] at a₁
    rw [expense,← Nat.sub_sub] at b₁
    exact ⟨a₁.1,ih a₁.2 b₁⟩

theorem Policy.mono (a₁ : Policy lit γ H i d xs) (h : d ≤ e) :
    Policy lit γ H i e xs := by
  induction xs generalizing d e with
  | nil => trivial
  | cons v xs ih =>
    rw [Policy] at a₁ ⊢
    refine ⟨fun b => ?_,ih a₁.2 (Nat.sub_le_sub_right h _)⟩
    obtain ⟨x,y,s,t⟩ := a₁.1 b
    exact ⟨x,y,s,fun g => t (h.trans_lt g)⟩

theorem unseen (v₁ : Under L xs) (h : i ∉ L) :
    expense i xs = 0 ∧ Policy lit γ H i d xs := by
  induction xs with
  | nil => exact ⟨rfl,trivial⟩
  | cons v xs ih =>
    have out : i ∉ v.domain := fun e => h ((v₁ _ (List.mem_cons_self ..)).2 e)
    obtain ⟨t,l⟩ := ih (fun v a => v₁ v (List.mem_cons_of_mem _ a))
    rw [expense,Policy,debit,ite_eq_right out,Nat.sub_zero,t]
    exact ⟨rfl,fun m => (out m).elim,l⟩

/-! Separate paths when joining disjoint postorder streams. A parent record decrements the distance exactly by its length. -/
structure Checks (lit : Mem Bool) (γ : Fin n → Bool) (H d : ℕ) (u : Fin n → Pile F)
    (L : Set (Fin n)) (xs : List (Slip F (Fin n))) : Prop where
  under : Under L xs
  cost : ∀ i ∈ L, expense i xs = pathLength (u i) (u i).2.1
  policy : ∀ i ∈ L, Policy lit γ H i d xs

theorem Checks.join (w₁ : Checks lit γ H d u L xs)
    (w₂ : Checks lit γ H d u J ys) (e₁ : Disjoint L J) :
    Checks lit γ H d u (L ∪ J) (xs++ys) := by
  constructor
  · intro v h
    rcases List.mem_append.mp h with m|m
    · exact ⟨(w₁.under _ m).1,fun _ g => .inl ((w₁.under _ m).2 g)⟩
    exact ⟨(w₂.under _ m).1,fun _ g => .inr ((w₂.under _ m).2 g)⟩
  · intro i h
    rw [expense_append]
    rcases h with h|h
    · have v := unseen (γ:=γ) (lit:=lit) (H:=H) (d:=d) w₂.under (Set.disjoint_left.mp e₁ h)
      rw [v.1,Nat.add_zero,w₁.cost _ h]
    have v := unseen (γ:=γ) (lit:=lit) (H:=H) (d:=d) w₁.under (Set.disjoint_left.mp e₁.symm h)
    rw [v.1,Nat.zero_add,w₂.cost _ h]
  rintro i (h|h)
  · exact (w₁.policy _ h).join (unseen w₂.under (Set.disjoint_left.mp e₁ h)).2
  have v := unseen (γ:=γ) (lit:=lit) (H:=H) (d:=d) w₁.under (Set.disjoint_left.mp e₁.symm h)
  exact v.2.join (by rw [v.1,Nat.sub_zero];exact w₂.policy _ h)

theorem Checks.push (m : AtHead z a p u S j B t)
    (pos : 0 < t) (qt : Mesh c γ H d u j (part a j))
    (w₁ : Checks c.virtual γ H (d-t) B.old (part a j) xs) :
    Checks c.virtual γ H d u (part a j) (Collect.flag a j B t::xs) := by
  constructor
  · intro v b
    rcases List.mem_cons.mp b with rfl|k
    · exact ⟨m.fixed,Set.Subset.refl _⟩
    exact w₁.under _ k
  · intro i h
    have l := travel_path (m.points.from_old i h) (m.points.exists_at _ h)
    rw [above,above,Nat.sub_zero,Nat.sub_zero,m.len _ h] at l
    rw [expense,w₁.cost _ h,l]
    simp [debit,Collect.flag,h]
  intro i h
  obtain ⟨w,b₁⟩ := qt.current (m.points.exists_at _ m.fixed)
  rw [m.len _ m.fixed] at b₁
  rw [Policy]
  refine ⟨fun _ => ⟨m.fixed,by change 0 < (t:ℤ);omega,w _ h,?_⟩,?_⟩
  · simpa only [Collect.flag,Int.toNat_natCast] using b₁
  simpa [debit,Collect.flag,h] using w₁.policy _ h

/-! The printed postorder stack inherits both the length profile and the row bound at all crossed levels. -/
def Account (lit : Mem Bool) (γ : Fin n → Bool) (H d : ℕ) (u : Fin n → Pile F)
    (L : Set (Fin n)) (b₀ b₁ : Replace.Packet F) :=
  ∃ xs, Chain n b₀ b₁ xs ∧ Checks lit γ H d u L xs

theorem account_join (m : AtHead z a p u S j B t)
    (r : B.Inside s j (part a j) P) (h : 0 < t)
    (qt : Mesh c γ H d u j (part a j))
    (v : Account c.virtual γ H (d-t) B.old (B.pin ⁻¹' centers B.pin (part a j)) b₀ b₁)
    (w : Account c.virtual γ H d u (a ⁻¹' (S \ {j})) (Collect.push z b₁) b₂) :
    Account c.virtual γ H d u (a ⁻¹' S) b₀ b₂ := by
  obtain ⟨xs,l,f⟩ := v
  obtain ⟨ys,e,g⟩ := w
  rw [m.cover r] at f
  have d₀ : Disjoint (a ⁻¹' (S \ {j})) (part a j) :=
    Set.disjoint_left.mpr fun _ g h => g.2 h
  have q₀ := g.join (Checks.push m h qt f) d₀
  have k : (a ⁻¹' (S \ {j})) ∪ (part a j) = a ⁻¹' S := by
    ext i
    change (a i ∈ S ∧ a i ≠ j) ∨ a i = j ↔ a i ∈ S
    have := m.mem
    grind
  rw [k] at q₀
  exact ⟨_,(l.push m).next e,q₀⟩

theorem scan_mesh (f : Covers z a p u S)
    (g : ∀ j ∈ S, Shelf s p u j (part a j) (T j))
    (q : ∀ j ∈ S, Past u π p j (part a j))
    (tr : ∀ j ∈ S, Mesh c γ H D u j (part a j))
    (l : Roll.depth z < d) :
    Account c.virtual γ H D u (a ⁻¹' S) b₀ (Collect.walk d z b₀).1 := by
  induction d generalizing z a p u S T b₀ D with
  | zero => omega
  | succ e ih =>
    by_cases t : ∀ i, a i ∈ S → (u i).2.1 = 0
    · rw [Collect.done (f.quiet t)]
      refine ⟨[],.nil _,by simp [Under],?_,fun _ _ => trivial⟩
      intro i h
      rw [t i h,path_zero]
      rfl
    obtain ⟨b,i,v,t₀,h₀⟩ := f.choose t
    have y := less i f.size ((f.head i v).trans h₀.symm)
      (by rw [(f.old i v).height];exact t₀)
    set j := a i
    have t₃ := q j v
    cases g j v with
    | flat _ _ b' _ =>
      exact False.elim (t₀.ne' ((t₃ i rfl).1.head.mp (b' _ rfl)))
    | @high _ _ _ _ _ B t x other h₁ l₀ r₀ c₁ a₀ j₀ _ z₀ =>
      have k : AtHead z a p u S j B t := ⟨f,v,x,h₀,l₀,r₀,c₁⟩
      have s₁ := ih (b₀:=b₀) (k.inner a₀) j₀
        (fun _ w => t₃.previous c₁ a₀ l₀ r₀ w) (fun _ m => (tr j v).down c₁ a₀ l₀ m) (by omega)
      have s₂ := ih (b₀:=Collect.push z (Collect.walk e (kids z) b₀).1) k.rest
        (fun _ h => g _ h.1) (fun _ h => q _ h.1) (fun _ h => tr _ h.1) (by omega)
      rw [Collect.step b]
      exact account_join k a₀ h₁ (tr j v) s₁ s₂

theorem collect_mesh (r : ∀ i, TrueDepth (u i))
    (e : ∀ i, i ∈ L ↔ a i ∈ L) (h : ∀ i ∉ L, (u i).2.1 = 0)
    (v : ∀ i, a (a i) = a i) (w : Roll.Shows z s p u a)
    (g : ∀ k ∈ centers a L, Shelf s p u k (part a k) (T k))
    (tr : ∀ j ∈ centers a L, Mesh c γ H D u j (part a j)) :
    ∃ xs, Reduce.Stack n (extract z) xs ∧ Checks c.virtual γ H D u L xs := by
  have f (k) (_ : k ∈ centers a L) : Past u (startPrices u a p) p k (part a k) := by
    intro i h'
    rw [startPrices,show a i = k from h']
    exact ⟨r _,rfl⟩
  have c₁ : Covers z a p u (centers a L) := by
    refine ⟨w.size,fun i _ => w.head i,fun i _ => w.price i,fun i _ => w.saved i,?_⟩
    intro i b
    rw [(w.saved _).height]
    exact h _ (fun h => b ⟨(e _).mp h,v i⟩)
  have k : Account c.virtual γ H D u (a ⁻¹' centers a L) (Collect.start z) (extract z) :=
    scan_mesh c₁ g f tr (Nat.lt_succ_self _)
  have eq : a ⁻¹' centers a L = L := Set.ext fun i =>
    ⟨fun g => (e _).mpr g.1,fun b => ⟨(e _).mp b,v i⟩⟩
  rw [eq] at k
  obtain ⟨xs,x₁,v₁⟩ := k
  exact ⟨_,⟨x₁.size.trans (zero_add _),x₁.reads _ (.refl _)⟩,v₁⟩

/-! Repeated pivots preserve cumulative branch lengths. A crossing inside a merged run still pays only for the same set of rows. -/
theorem Policy.fuse (a₁ : Policy lit γ H i d (v::w::xs))
    (j₁ : Joins v w) :
    Policy lit γ H i d (Fold.joined v w::xs) ∧
      expense i (Fold.joined v w::xs) = expense i (v::w::xs) := by
  rw [Policy,Policy] at a₁
  have area := j₁.2
  by_cases t₀ : i ∈ w.domain
  · obtain ⟨_,p₁,_⟩ := a₁.1 (area.symm ▸ t₀)
    obtain ⟨p₂,p₃,f₀,b₀⟩ := a₁.2.1 t₀
    have z₀ := a₁.2.2
    simp only [debit,area,ite_eq_left t₀] at b₀ z₀
    have sz : (w.width+v.width).toNat = v.width.toNat+w.width.toNat := by omega
    rw [Policy]
    refine ⟨⟨fun _ => ⟨p₂,show 0 < w.width+v.width by omega,f₀,?_⟩,?_⟩,?_⟩
    · change d < (w.width+v.width).toNat → Bequest γ H w.center w.domain
      exact fun y => b₀ (by omega)
    · simpa only [debit,Fold.joined,ite_eq_left t₀,sz,Nat.sub_sub] using z₀
    simp only [expense,debit,area,Fold.joined,ite_eq_left t₀,sz,Nat.add_assoc]
  have r := a₁.2.2
  simp only [debit,area,ite_eq_right t₀,Nat.sub_zero] at r
  have gone : debit i (Fold.joined v w) = 0 := by
    rw [debit,ite_eq_right (show i ∉ (Fold.joined v w).domain from t₀)]
  rw [Policy]
  refine ⟨⟨fun m => (t₀ m).elim,?_⟩,?_⟩
  · rwa [gone,Nat.sub_zero]
  rw [expense,gone,Nat.zero_add,expense,expense]
  simp only [debit,area,ite_eq_right t₀,Nat.zero_add]

theorem Policy.pack (q : Policy lit γ H i d xs) :
    Policy lit γ H i d (Fold.fold xs) ∧ expense i (Fold.fold xs) = expense i xs := by
  induction xs generalizing d with
  | nil => exact ⟨q,rfl⟩
  | cons v xs ih =>
    rw [Policy] at q
    obtain ⟨w,b₀⟩ := ih q.2
    rw [Fold.fold]
    have k : Policy lit γ H i d (v::Fold.fold xs) := ⟨q.1,w⟩
    have e : expense i (v::Fold.fold xs) = expense i (v::xs) := by rw [expense,expense,b₀]
    cases h : Fold.fold xs with
    | nil => rw [h] at k e;exact ⟨k,e⟩
    | cons w ys =>
      rw [h] at k e
      rw [Fold.insert]
      split
      next j₁ =>
        obtain ⟨p₁,s₁⟩ := k.fuse j₁
        exact ⟨p₁,s₁.trans e⟩
      exact ⟨k,e⟩

/-! Removing two-axis cells shortens only real paths. Every marked path retains its full accumulated length. -/
theorem Policy.omit_pairs (q : Policy lit γ H i d xs) :
    Policy lit γ H i d (broad xs) ∧ (lit i.val = true → expense i (broad xs) = expense i xs) := by
  induction xs generalizing d with
  | nil => exact ⟨q,fun _ => rfl⟩
  | cons v xs ih =>
    rw [Policy] at q
    obtain ⟨w,b₀⟩ := ih q.2
    rw [broad,List.filter_cons]
    split
    · exact ⟨⟨q.1,w⟩,fun h => congrArg (debit i v + ·) (b₀ h)⟩
    next r =>
      refine ⟨w.mono (Nat.sub_le ..),?_⟩
      intro h
      have z₀ : i ∉ v.domain := by
        intro e
        have t₀ : Tiny v.domain := by simpa [tiny] using r
        obtain ⟨a,b,f⟩ := t₀
        apply (q.1 e).2.2.1 h
        exact ⟨a,b,fun j m => by simpa [f] using m⟩
      rw [expense,debit,ite_eq_right z₀,Nat.zero_add]
      exact b₀ h

theorem Policy.normalize (q : Policy lit γ H i d xs) :
    Policy lit γ H i d (broad (Fold.fold xs)) ∧
    (lit i.val = true → expense i (broad (Fold.fold xs)) = expense i xs) :=
  let k := q.pack
  ⟨k.1.omit_pairs.1,fun h => (k.1.omit_pairs.2 h).trans k.2⟩

theorem stack_unique (w : Reduce.Stack n κ xs) (e : Reduce.Stack n κ ys) : xs = ys :=
  Collect.Balance.unique_read w.2 e.2 (w.1.symm.trans e.1)

/-! A postorder packet carries the row limit above the threshold and the residual length on each virtual axis. -/
section
variable {len : Mem ℕ}

def Carried (lit : Mem Bool) (γ : Fin n → Bool) (H D t : ℕ) (len : Mem ℕ)
    (κ : Replace.Packet F) :=
  ∃ xs, Reduce.Stack n κ xs ∧
    (∀ i, Policy lit γ H i (4*D+t) xs) ∧
    (∀ i : Fin n, lit i.val = true →
      expense i xs ≤ 4*D+t ∧ 4*D < expense i xs + len i.val + t)

theorem Carried.normalized (u : Carried lit γ H D t len κ)
    (tr : Reduce.Peel.Trace n κ τ) : Carried lit γ H D t len τ := by
  obtain ⟨xs,e,w,r⟩ := u
  obtain ⟨ys,f,st⟩ := tr
  obtain rfl := stack_unique e f
  refine ⟨_,st,fun i => (w i).normalize.1,?_⟩
  intro i h
  rw [(w i).normalize.2 h]
  exact r i h

theorem Carried.bounded (u : Carried lit γ H D t len κ) :
    Carried lit γ H D t len (boundPacket n κ) :=
  u

end

end Bound
end

end NR53.Branched.Rescan.Period
