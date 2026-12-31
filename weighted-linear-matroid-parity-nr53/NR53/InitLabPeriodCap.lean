import NR53.InitLabPeriodTall
import NR53.QuotaExtract

/-! The heavy part of a path ends when its row count first falls to the local threshold. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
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

inductive Cap (γ : Fin n → Bool) (H : ℕ) :
    ℕ → (Fin n → Pile F) → Set (Fin n) → Prop
  | small {D : ℕ} {u : Fin n → Pile F} {L : Set (Fin n)}
      (size : (Bands.rows γ L).card ≤ H) : Cap γ H D u L
  | flat {D : ℕ} {u : Fin n → Pile F} {L : Set (Fin n)}
      (empty : ∀ i ∈ L, (u i).2.1 = 0) : Cap γ H D u L
  | high {D : ℕ} {u : Fin n → Pile F} {L : Set (Fin n)} {j : Fin n}
      {B : Plate F n} {s : Fin n → ℤ} {P : FamilyOut F (Fin n)}
      (pts : B.Points u L) (info : B.Inside s j L P)
      (children : ∀ i ∈ centers B.pin L, Cap γ H D B.old (B.cell i)) :
      Cap γ H (D+1) u L

theorem Cap.change (v : Cap γ H D u L)
    (e : ∀ i ∈ L, Pile.Same (u i) (g i)) : Cap γ H D g L := by
  cases v with
  | small y => exact .small y
  | flat y => exact .flat fun i m => (e i m).height.symm.trans (y i m)
  | high x y f => exact .high (x.change (fun i m => .inr (e i m))) y f

def overhead (γ : Fin n → Bool) (H : ℕ) (L : Set (Fin n)) :=
  if H < (Bands.rows γ L).card then 1 else 0

theorem Cap.divide (v : Cap γ H D u L) (e : B.Points u L)
    (y : B.Inside s j L P) (b : j ∈ L) :
    overhead γ H L ≤ D ∧
    ∀ i ∈ centers B.pin L, Cap γ H (D-overhead γ H L) B.old (B.cell i) := by
  by_cases l : H < (Bands.rows γ L).card
  · rw [overhead,ite_eq_left l]
    cases v with
    | small w => exact (not_lt.mpr w l).elim
    | flat w => exact ((e.exists_at j b).ne' (w j b)).elim
    | @high D _ _ _ B' _ _ u₀ t f =>
      have same (k) (h : k ∈ L) : B'.pin k = B.pin k :=
        Fin.ext ((u₀.head k h).symm.trans (e.head k h))
      refine ⟨Nat.succ_pos _,?_⟩
      intro i m
      have h : i ∈ centers B'.pin L := ⟨m.1,(same i m.1).trans m.2⟩
      have eq : B'.cell i = B.cell i := by
        ext k
        exact ⟨fun g => (same _ (t.subset _ h g)).symm.trans g,
          fun g => (same _ (y.subset _ m g)).trans g⟩
      have q := f i h
      rw [eq] at q
      refine q.change ?_
      intro k w
      have r := y.subset i m w
      have a := e.from_old _ r
      exact (u₀.from_old _ r).trans
        ⟨a.len.symm,a.height.symm,fun _ b => (a.cells _ (b.trans_eq a.height.symm)).symm⟩
  rw [overhead,ite_eq_right l]
  exact ⟨Nat.zero_le _,fun i m => .small
    ((card_le_card (Bands.rows_sub (y.subset i m))).trans (le_of_not_gt l))⟩

/-! Branches in disjoint cells contribute to separate paths in the filtered postorder. -/
theorem not_tall (v : Under L xs) (r : i ∉ L) :
    (xs.map Bands.stamp).filter (tallAt γ H i) = [] := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have y : i ∉ a.domain := fun e => r ((v _ (List.mem_cons_self ..)).2 e)
    have z := ih (fun _ e => v _ (List.mem_cons_of_mem _ e))
    simp [tallAt,Bands.stamp,y] at z ⊢
    exact z

theorem join_tall {G : Set (Fin n)} (f : Under L xs) (g : Under G ys)
    (q : Disjoint L G) (u : TallBound n γ H D xs) (v : TallBound n γ H D ys) :
    TallBound n γ H D (xs++ys) := by
  intro i
  rw [List.map_append,List.filter_append]
  by_cases w : i ∈ L
  · rw [not_tall g (Set.disjoint_left.mp q w),List.append_nil]
    exact u i
  rw [not_tall f w,List.nil_append]
  exact v i

theorem raise_tall {b : Slip F (Fin n)} (e : overhead γ H b.domain ≤ D)
    (v : TallBound n γ H (D-overhead γ H b.domain) xs) :
    TallBound n γ H D (b::xs) := by
  intro i
  have h := v i
  rw [List.map_cons,List.filter_cons]
  split
  next w =>
    have v₀ : H < (Bands.rows γ b.domain).card := (of_decide_eq_true w).2
    rw [overhead,ite_eq_left v₀] at e h
    rw [List.length_cons]
    omega
  exact h.trans (Nat.sub_le _ _)

def CapTape (γ : Fin n → Bool) (H D : ℕ) (a : Fin n → Fin n) (S : Set (Fin n))
    (b₀ b₁ : Replace.Packet F) :=
  ∃ xs, Chain n b₀ b₁ xs ∧ Under (a ⁻¹' S) xs ∧ TallBound n γ H D xs

theorem join_caps (m : AtHead z a p u S j B t)
    (r : B.Inside s j (part a j) P) (h : overhead γ H (part a j) ≤ D)
    (v : CapTape γ H (D-overhead γ H (part a j))
      B.pin (centers B.pin (part a j)) b₀ b₁)
    (w : CapTape γ H D a (S \ {j}) (Collect.push z b₁) b₂) :
    CapTape γ H D a S b₀ b₂ := by
  obtain ⟨xs,c,g,f⟩ := v
  obtain ⟨ys,e,q,l⟩ := w
  rw [m.cover r] at g
  have y : Under (part a j) (flag a j B t::xs) := by
    intro z b
    rcases List.mem_cons.mp b with rfl|k
    · exact ⟨m.fixed,Set.Subset.refl _⟩
    exact g _ k
  have d : Disjoint (a ⁻¹' (S \ {j})) (part a j) :=
    Set.disjoint_left.mpr fun _ g h => g.2 h
  refine ⟨_,(c.push m).next e,?_,join_tall q y d l (raise_tall h f)⟩
  intro v b
  rcases List.mem_append.mp b with t|t
  · exact ⟨(q _ t).1,fun _ h => ((q _ t).2 h).1⟩
  exact ⟨(y _ t).1,fun _ h => m.here ((y _ t).2 h)⟩

/-! A walk of the source piles reads at most the prescribed number of large ancestors per axis. -/
theorem scan_caps (f : Covers z a p u S)
    (g : ∀ j ∈ S, Shelf s p u j (part a j) (T j))
    (q : ∀ j ∈ S, Past u π p j (part a j))
    (tr : ∀ j ∈ S, Cap γ H D u (part a j))
    (l : Roll.depth z < d) :
    CapTape γ H D a S b₀ (Collect.walk d z b₀).1 := by
  induction d generalizing z a p u S T b₀ D with
  | zero => omega
  | succ e ih =>
    by_cases t : ∀ i, a i ∈ S → (u i).2.1 = 0
    · rw [Collect.done (f.quiet t)]
      exact ⟨[],.nil _,by simp [Under],fun _ => Nat.zero_le _⟩
    obtain ⟨b,i,v,t₀,h₀⟩ := f.choose t
    have y := less i f.size ((f.head i v).trans h₀.symm)
      (by rw [(f.old i v).height];exact t₀)
    set j := a i
    have t₃ := q j v
    cases g j v with
    | flat _ _ b' _ =>
      exact False.elim (t₀.ne' ((t₃ i rfl).1.head.mp (b' _ rfl)))
    | @high _ _ _ _ _ B t x other h₁ l₀ r₀ c a₀ j₀ _ z₀ =>
      have k : AtHead z a p u S j B t := ⟨f,v,x,h₀,l₀,r₀,c⟩
      obtain ⟨m,w⟩ := (tr j v).divide c a₀ x
      have s₁ := ih (b₀:=b₀) (k.inner a₀) j₀
        (fun _ w => t₃.previous c a₀ l₀ r₀ w) w (by omega)
      have s₂ := ih (b₀:=Collect.push z (Collect.walk e (kids z) b₀).1) k.rest
        (fun _ h => g _ h.1) (fun _ h => q _ h.1) (fun _ h => tr _ h.1) (by omega)
      rw [Collect.step b]
      exact join_caps k a₀ m s₁ s₂

theorem collect_caps (r : ∀ i, TrueDepth (u i))
    (e : ∀ i, i ∈ L ↔ a i ∈ L) (h : ∀ i ∉ L, (u i).2.1 = 0)
    (v : ∀ i, a (a i) = a i) (w : Roll.Shows z s p u a)
    (g : ∀ k ∈ centers a L, Shelf s p u k (part a k) (T k))
    (tr : ∀ j ∈ centers a L, Cap γ H D u (part a j)) :
    Stature n γ H D (extract z) := by
  have f (k) (_ : k ∈ centers a L) : Past u (startPrices u a p) p k (part a k) := by
    intro i h'
    rw [startPrices,show a i = k from h']
    exact ⟨r _,rfl⟩
  have c : Covers z a p u (centers a L) := by
    refine ⟨w.size,fun i _ => w.head i,fun i _ => w.price i,fun i _ => w.saved i,?_⟩
    intro i b
    rw [(w.saved _).height]
    exact h _ (fun h => b ⟨(e _).mp h,v i⟩)
  have k : CapTape γ H D a (centers a L) (Collect.start z) (extract z) :=
    scan_caps c g f tr (Nat.lt_succ_self _)
  obtain ⟨xs,x,_,u⟩ := k
  exact stature_of ⟨x.size.trans (zero_add _),x.reads _ (.refl _)⟩ u

end NR53.Branched.Rescan.Period
