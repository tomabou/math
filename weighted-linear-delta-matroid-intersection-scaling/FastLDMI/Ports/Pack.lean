import FastLDMI.Ports.Fold

/-!
# Compression of hub copies at terminals

A regular selected support in the duplicated matrix uses a partial
injection of arms to hubs. This applies both at the root and to the
two distinguished probes in a child.
-/
open Matrix Finset Sum LDMI FastLDMI.Star
open scoped Matrix
namespace FastLDMI.Polar.Port
variable {T V K : Type} [Fintype T] [Fintype V] [DecidableEq T] [DecidableEq V] [Field K]
  {J d : Finset V} {t : Finset T} {hub : V → V}
  {B : Matrix V V K} {f r : V → K}

def pack (hub : V → V) : Axes T V → T ⊕ V := Sum.map id (pointer hub)

omit [Fintype T] [Fintype V] in
theorem pack_image (hub : V → V) (t : Finset T) (d : Finset V) :
    (axes t d).image (pack hub) = t.disjSum (spread hub d) := by
  ext x
  rw [mem_image]
  rcases x with i|i
  · simp [pack,Sum.exists]
  · simp [pack,Sum.exists,spread,axes]

omit [Fintype T] [Fintype V] [DecidableEq V] [DecidableEq T] in
theorem pack_inj : Set.InjOn (pack (T := T) hub) ↑(axes t d) ↔ Distinct hub d := by
  refine ⟨fun h i x j y e => Sum.inr.inj
    (@h (.inr i) (inr_mem_disjSum.mpr x) (.inr j) (inr_mem_disjSum.mpr y) (congrArg Sum.inr e)),?_⟩
  rintro h (i|i) x (j|j) y e
  · exact congrArg Sum.inl (show i = j from Sum.inl.inj e)
  · exact (Sum.inl_ne_inr e).elim
  · exact (Sum.inr_ne_inl e).elim
  · exact congrArg Sum.inr (h (inr_mem_disjSum.mp x) (inr_mem_disjSum.mp y) (Sum.inr.inj e))

theorem packed (A : Mat (T ⊕ V) K) (hub : V → V) (t : Finset T) (d : Finset V) :
    Reg (fun i j => A (pack hub i) (pack hub j)) (axes t d) ↔
      Distinct hub d ∧ Reg A (t.disjSum (spread hub d)) := by
  rw [reg_fold (j := pack hub) (B := A) (fun _ _ _ _ => rfl),pack_image,pack_inj]

def probes (B : Matrix V V K) (f r : V → K) : Mat (Bool ⊕ V) K
  | inl _, inl _ => 0
  | inl b, inr j => target f r b j
  | inr i, inl b => -target f r b i
  | inr i, inr j => -B i j

omit [DecidableEq V] [Fintype V] in
theorem pack_probes (hub : V → V) (B : Matrix V V K) (f r : V → K) :
    duplicate hub B f r = fun i j => probes B f r (pack hub i) (pack hub j) := by
  funext i j; rcases i with i|i <;> rcases j with j|j <;> rfl

omit [DecidableEq V] in
theorem probes_null (x : Bool ⊕ V → K) :
    Null (probes B f r) (univ.disjSum J) x ↔
      Supp J (x ∘ inr) ∧ f ⬝ᵥ (x ∘ inr) = 0 ∧ r ⬝ᵥ (x ∘ inr) = 0 ∧
      ∀ j ∈ J, (B *ᵥ (x ∘ inr)) j =
        ((-x (inl false)) • f + (-x (inl true)) • r) j := by
  have t (b : Bool) : mv (probes B f r) x (inl b) = target f r b ⬝ᵥ (x ∘ inr) := by
    rw [mv,Fintype.sum_sum_type]; simp [probes,dotProduct]
  have y (i : V) : mv (probes B f r) x (inr i) = 0 ↔
      (B *ᵥ (x ∘ inr)) i = ((-x (inl false)) • f + (-x (inl true)) • r) i := by
    rw [mv,Fintype.sum_sum_type,Fintype.sum_bool]
    simp only [probes,neg_mul,sum_neg_distrib,target,if_true,Bool.false_eq_true,if_false,
      Pi.add_apply,Pi.smul_apply,smul_eq_mul,mulVec,dotProduct,Function.comp_apply]
    rw [add_neg_eq_zero]
    simp only [mul_comm,add_comm,eq_comm]
  constructor
  · intro a
    exact ⟨fun i n => a.1 (.inr i) (by simpa using n),
       (t false).symm.trans (a.2 _ (by simp)),(t true).symm.trans (a.2 _ (by simp)),
       fun j m => (y j).mp (a.2 _ (by simpa using m))⟩
  · rintro ⟨a,b,c,d⟩
    constructor
    · rintro (i|i) n
      · simp at n
      · exact a i (by simpa using n)
    · rintro (i|i) m
      · rw [t]; cases i; exact b; exact c
      · exact (y _).mpr (d i (by simpa using m))

omit [DecidableEq V] in
theorem probes_reg :
    Reg (probes B f r) (univ.disjSum J) ↔ KernelTest B J f r := by
  constructor
  · intro g z a b u s t m
    let x := Sum.elim (fun i : Bool => if i then -b else -a) z
    have w : Null (probes B f r) (univ.disjSum J) x := by
      refine (probes_null x).mpr ⟨u,s,t,?_⟩
      simpa [x,Function.comp_def] using m
    exact ⟨funext fun i => g _ w (inr i),by simpa [x] using g _ w (inl false),
      by simpa [x] using g _ w (inl true)⟩
  · intro g x e
    obtain ⟨s,u,v,y⟩ := (probes_null _).mp e
    obtain ⟨i,d,a⟩ := g _ _ _ s u v y
    rintro ((_ | _) | j)
    · exact neg_eq_zero.mp d
    · exact neg_eq_zero.mp a
    · exact congrFun i j

theorem pass_iff (hub : V → V) (B : Matrix V V K) (f r : V → K) :
    Pass hub B f r ↔ ∃ d, Distinct hub d ∧ KernelTest B (spread hub d) f r := by
  simp only [Pass,Complete,pack_probes,packed,probes_reg]

end FastLDMI.Polar.Port
