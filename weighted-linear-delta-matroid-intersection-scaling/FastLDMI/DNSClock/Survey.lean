import FastLDMI.DNSClock.Run
import FastLDMI.CounterAudit.Return

namespace FastLDMI.DNSClock
open Arms Arms.DNS CounterAudit
open CounterAudit.Sizes
open FastLDMI.Arms.Dag (Measured)

noncomputable section
variable {V K : Type} [Field K] [DecidableEq K] [DecidableEq V]

/-! The recursive survey uses the new concrete cut at every split. The result
retains the named output sequence and the exact elapsed time of DNS.Fresh. -/

section

open Audit.Sites
variable {h : V → V} {B : Matrix V V K} {k m : ℕ}
  {l : List V} {L : List (Label V K)}

mutual
inductive Survey (h : V → V) (B : Matrix V V K) (k : ℕ) :
    List V → List (Label V K) → ℕ → Prop
  | empty : Survey h B k [] [] emptyFee
  | init {v l P m} {t : Measured (Sizes.Tree V)} :
      t = Sizes.prepare B (v :: l) v k (v :: l) →
      Visit h B k (v :: l) (partners h (v :: l)).result v (v :: l) t.result P m →
      Survey h B k (v :: l) P (startFee+(partners h (v :: l)).time+t.time+m)

inductive Visit (h : V → V) (B : Matrix V V K) (k : ℕ) :
    List V → (V → V) → V → List V → Sizes.Tree V → List (Label V K) → ℕ → Prop
  | leaf {xs mate v l T p b} : Sizes.short K v l = ⟨some p,b⟩ →
      Visit h B k xs mate v l T [p] b
  | split {xs mate v l T} {c : Measured (Halves V K)} {P u L R j b m a} :
      Sizes.short K v l = ⟨none,a⟩ → c = divideAt B mate xs k v l T →
      PourRows h B c.result.left.data c.result.column P u j →
      Survey h B k u L b →
      Visit h B k xs mate v c.result.right.data c.result.root R m →
      Visit h B k xs mate v l T (splice P L R).result
        (a+28+c.time+j+b+m+(splice P L R).time)
end

theorem to_sized (z : Survey h B k l L m) : Sizes.Survey h B k l L m := by
  induction z using Survey.rec (motive_2 := fun xs mate v l T P m _ =>
      Sizes.Visit h B k xs mate v l T P m) with
  | empty => exact .empty
  | init e _ ih => exact .init e ih
  | leaf e => exact .leaf e
  | split x e r _ _ g p =>
    rw [divideAt_eq] at e
    exact .split x e r g p

theorem from_sized (z : Sizes.Survey h B k l L m) : Survey h B k l L m := by
  induction z using Sizes.Survey.rec (motive_2 := fun xs mate v l T P m _ =>
      Visit h B k xs mate v l T P m) with
  | empty => exact .empty
  | init e _ ih => exact .init e ih
  | leaf e => exact .leaf e
  | split x e r _ _ g p =>
    rw [← divideAt_eq] at e
    exact .split x e r g p

theorem survey_iff : Survey h B k l L m ↔ Sizes.Survey h B k l L m :=
  ⟨to_sized,from_sized⟩

open LDMI Arms.Coordinates in
theorem fresh_iff {P : List (Site V K)} {d : Axis V} {s : Finset V} (a : l = order d s) :
    DNS.Fresh d h B k s P m ↔
      ∃ R, Survey h B k l R m ∧ Audit.Sites.project R = P ∧ Named d R := by
  simp only [survey_iff,Sizes.fresh_iff a]

end

/-! Projection back to the original return types. These maps erase headers in
specifications. No caller runs an erasure traversal. -/

section

omit [DecidableEq V] in
theorem empty (s : Seg V) :
    standby (encode s) = observe out (Seg.standby s 0) := rfl

def withoutSizes : Sizes.Tree V → Seg V
  | .leaf x b => .leaf x b
  | .fork n c f a b =>
    .fork n ⟨c.name,fun i => (c.row i).data⟩ f (withoutSizes a) (withoutSizes b)

omit [DecidableEq V] in
theorem without_encode (s : Seg V) : withoutSizes (encode s) = s := by
  induction s with
  | leaf => rfl
  | fork n c f a b l r =>
    simp only [encode,withoutSizes,l,r]
    rfl

theorem exact_collect (B : Matrix V V K) (i j : V) (c : K) (b : ℕ) (s : Seg V) :
    observe (fun x => (withoutSizes x.1,x.2.data)) (collect B i j c b (encode s)) =
      Seg.collect B i j c b s := by
  simp only [collect_ok,observe,out,view,without_encode]

theorem exact_disable (B : Matrix V V K) (l : List V) (i : ℕ) (s : Seg V) :
    observe withoutSizes (disable B l i (encode s)) = Seg.disable B l i s := by
  simp only [disable_ok,observe,without_encode]

variable (D : Mode V K) {e : Operations V} (h : Match (rules D) e)

include h in
theorem cast_ok (a : Search V) (x y : V) (l : List V) (p q : Pin V) :
    cast D (state a) x y l p q =
      observe (fun b => Action.next (state b)) (Search.contract e a x y l p q) := by
  rw [cast,Sizes.contract_ok h]
  rfl

include h in
theorem command_ok (m : ℕ) (a : Search V) :
    command D m (state a) = match Search.command e m a with
    | .stop u => ⟨.stop u,Search.tick⟩
    | .step y t => ⟨.next (state y),t⟩ := by
  rw [command_eq,Sizes.command_ok h]
  cases Search.command e m a <;> rfl

include h in
theorem exact_run (m k : ℕ) (a : Search V) :
    observe (fun x => (withoutSizes x.1,x.2)) (run D m k (state a)) =
      Search.run e m k a := by
  simp only [run_ok D h,observe,Sizes.project,without_encode]

end

end
end FastLDMI.DNSClock
