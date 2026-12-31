import NR53.Loops

/-! A rule for constant fanout recursive calls. The hypotheses are
per-call bounds for actual compiled programs. The recurrence charges
the accumulator loop and all children, including their preparation. -/
set_option autoImplicit false
namespace NR53
variable {F X Y : Type} [Field F] [DecidableEq F]

def ComputesOn (F : Type) [Field F] [DecidableEq F] (valid : X → Prop)
    (f : X → Y) (t : X → ℕ) : Prop :=
  ∃ p : Code F X Y, ∀ x, valid x → (p.run x).1 = f x ∧ (p.run x).2 ≤ t x

structure Recipe (X Y : Type) where
  arity : ℕ
  zero : Y
  leaf : X → Y
  child : X × ℕ → X
  merge : ((X × ℕ) × Y) × Y → Y

namespace Recipe
variable (R : Recipe X Y)

def eval : ℕ → X → Y
  | 0, x => R.leaf x
  | d+1, x =>
    scan R.zero (fun i acc => R.merge (((x,i),acc),eval d (R.child (x,i)))) R.arity

def time (fan overhead : ℕ) (extra : ℕ → ℕ) : ℕ → ℕ
  | 0 => overhead
  | d+1 => overhead + fan * (extra d + time fan overhead extra d + 2)

def discardDepth : Code F (((X × ℕ) × ℕ) × Y) (X × ℕ) :=
  .pair (.seq .fst (.seq .fst .fst)) (.seq .fst .snd)

def liftMerge (m : Code F (((X × ℕ) × Y) × Y) Y) :
    Code F (((((X × ℕ) × ℕ) × Y) × Y)) Y :=
  .seq (.pair (.seq .fst (.pair discardDepth .snd)) .snd) m

theorem implement (P : ℕ → X → Prop)
    (h₀ : Fixed F R.leaf) (hz : Fixed F (fun _ : X => R.zero))
    {u v : X → ℕ}
    (hc : Computes F R.child (fun t => u t.1))
    (hm : Computes F R.merge (fun t => v t.1.1.1))
    (extra : ℕ → ℕ) (cost : ∀ d x, P (d+1) x → u x + v x ≤ extra d)
    (sub : ∀ d x, P (d+1) x → ∀ i < R.arity, P d (R.child (x,i))) :
    ∃ H, ComputesOn F (fun z : X × ℕ => P z.2 z.1) (fun z => R.eval z.2 z.1)
      (fun z => time R.arity H extra z.2) := by
  obtain ⟨a,p,hp⟩ := h₀
  obtain ⟨b,z,hz⟩ := hz
  obtain ⟨q,hq⟩ := hc
  obtain ⟨m,hmm⟩ := hm
  let H := a+b+5
  let start : Code F (X × ℕ) (ℕ × Y) := .pair (.num R.arity) (.seq .fst z)
  let pre : Code F (((X × ℕ) × ℕ) × Y) X := .seq discardDepth q
  let done : Code F ((X × ℕ) × Y) Y := .snd
  let code : Code F (X × ℕ) Y := .divide p start pre (liftMerge m) done
  let call := descend p.run start.run pre.run (liftMerge m).run done.run
  refine ⟨H,code,?_⟩
  rintro ⟨x,d⟩ h
  change P d x at h
  change (call d x).1 = R.eval d x ∧ (call d x).2 ≤ time R.arity H extra d
  induction d generalizing x with
  | zero =>
    simp only [call,descend,eval,time]
    have : (p.run x).2 ≤ a := (hp x).2
    exact ⟨(hp x).1,by unfold H; omega⟩
  | succ d ih =>
    let state := scan R.zero (fun i acc => R.merge (((x,i),acc),R.eval d (R.child (x,i))))
    let body := fun t : ((X × ℕ) × ℕ) × Y =>
      let arg := pre.run t
      let recVal := call d arg.1
      let out := (liftMerge m).run (t,recVal.1)
      (out.1,arg.2+recVal.2+out.2)
    have hs := iterations_bound body (x,d) state
      (extra d + time R.arity H extra d) R.arity (by
        intro i hi
        obtain ⟨eq,le⟩ := ih _ (sub d x h i hi)
        have hc' := hq (x,i)
        have hm' := hmm (((x,i),state i),R.eval d (R.child (x,i)))
        simp only [body,pre,liftMerge,discardDepth,Code.run,Nat.zero_add,
          Nat.add_zero,hc'.1,eq]
        refine ⟨hm'.1,?_⟩
        have := cost d x h
        have h1 : (q.run (x,i)).2 ≤ u x := hc'.2
        have h2 : (m.run (((x,i),state i),R.eval d (R.child (x,i)))).2 ≤ v x := hm'.2
        omega)
    have hb := (hz x).2
    have he : (start.run (x,d)).1 = (R.arity,state 0) :=
      Prod.ext rfl (hz x).1
    have hl : (start.run (x,d)).2 ≤ 1+b :=
      Nat.add_le_add_left (by simpa [Code.run] using hb : ((Code.fst (Y := ℕ) |>.seq z).run (x,d)).2 ≤ b) _
    change (descend _ _ _ _ _ (d+1) x).1 = _ ∧
      (descend _ _ _ _ _ (d+1) x).2 ≤ _
    rw [descend,he]
    change (iterations body (x,d) (state 0) R.arity).1 = state R.arity ∧
      2 + (start.run (x,d)).2 + (iterations body (x,d) (state 0) R.arity).2 + 0 ≤
      H + R.arity * (extra d + time R.arity H extra d + 2)
    have le := hs.2
    have hpos : 2 + (1+b) + 1 ≤ H := by unfold H; omega
    exact ⟨hs.1,by omega⟩

end Recipe
end NR53
