import FastLDMI.Audit.Mass.Transmit

/-! # The checked history has the required domains at every call

The two executions agree digit by digit. The initial data, order, masks
and prices come from the recorded program throughout.
-/

namespace FastLDMI.Audit.Mass
open LDMI Numeric Numeric.Entry Numeric.Dispatch CallTree Global History
noncomputable section
set_option maxHeartbeats 330000
set_option synthInstance.maxSize 2500
set_option maxRecDepth 3700

variable {K : Type} [Field K] [DecidableEq K] {m i t W : ℕ}
    {p : Global.Bank m i K} {v : Global.Vouchers} {k : Global.Prices}
    {h : 0 < m} {j : Page p} {l : List (Page p)} {A : Dual.Instance i K}
    {a : Scaling.Arg (Dual.Instance i K) i}
    {y old : Dual.Result m i (Global.Slot m i K)}
open Scaling Scaling.Driver

variable {u z z' : StageAt m i K} {t' : ℕ}
    (bank : Covered p v k)
include bank

theorem start_stamp (g : Dual.startTask (tagged h A j) a z t)
    (r : Dual.startTask (overseen h p v) a z' t') :
    z = z' ∧ Stamped v j := by
  obtain ⟨_,_,_,s,⟨_,_,⟨_,_,_,⟨rfl,rfl⟩,x,rfl⟩,rfl,rfl⟩,rfl⟩ := g
  obtain ⟨_,_,_,m,⟨_,_,⟨_,_,_,⟨rfl,rfl⟩,y,rfl⟩,rfl,rfl⟩,rfl⟩ := r
  have f : Task.Deterministic (Task.seq (prep (Dual.Instance i K) i)
      (Scaling.Driver.place (Dual.Instance i K) i)) := by
    apply Task.Deterministic.seq
    · exact Shield.prep_det
    exact Shield.place_det
  obtain ⟨rfl,_⟩ := f s m
  have b := ((Global.det h p).functional bank.det h).deterministic
  refine ⟨?_,stamp_first bank x y⟩
  have w := (mounts (programs h p) (engine p) (Global.cache p v)).first y
  exact Prod.ext rfl (b.1 ((untag j).1.map x) w).1

theorem next_stamp (g : Scaling.Driver.advance (tagged h A j) u z t)
    (r : Scaling.Driver.advance (overseen h p v) u z' t') :
    z = z' ∧ Stamped v j := by
  rcases g with ⟨_,_,_,⟨_,_,_,⟨rfl,rfl⟩,⟨_,_,⟨_,_,_,⟨rfl,rfl⟩,x,rfl⟩,rfl,rfl⟩,rfl⟩,
    ⟨rfl,rfl⟩,rfl⟩
  rcases r with ⟨_,_,_,⟨_,_,_,⟨rfl,rfl⟩,⟨_,_,⟨_,_,_,⟨rfl,rfl⟩,y,rfl⟩,rfl,rfl⟩,rfl⟩,
    ⟨rfl,rfl⟩,rfl⟩
  have b := ((Global.det h p).functional bank.det h).deterministic
  refine ⟨?_,stamp_next bank x y⟩
  have w := (mounts (programs h p) (engine p) (Global.cache p v)).next y
  exact Prod.ext rfl (b.2 ((untag j).2.map x) w).1

theorem loop_stamp (r : HistoryLoop h p A u z t l) (d : digitLoop (overseen h p v) u z' t') :
    ∀ j ∈ l, Stamped v j := by
  induction r generalizing z' t' with
  | stop => exact fun _ h => (List.not_mem_nil h).elim
  | step go hit _ ih =>
    cases d with
    | stop _ done => simp [done] at go
    | step _ run tail =>
      obtain ⟨rfl,cut⟩ := next_stamp bank hit run
      intro j a
      rcases List.mem_cons.mp a with rfl|b
      · exact cut
      exact ih tail j b

theorem stamps {f : ℕ} {answer : Fin i → Bool} {c : Fin i → ℤ}
    (size : 2*i+2 ≤ m)
    (rate : Numeric.Dispatch.Rate (engine p).data.M (engine p).Q p.scale f)
    (alt : Alt A) (ok : ∃ d, Complete A d) (iso : First.isolated A)
    (hc : ∀ j, (c j).natAbs ≤ sourceBound p.n W)
    (r : Recorded h p A l (A,p.n,c) answer t) :
    ∀ j ∈ l, Stamped v j := by
  have s := licensed (bank.supply h size)
  obtain ⟨u,b,d,_,_⟩ := (Raw.licensed s).optimize h rate A alt ok iso c hc
  have g := (d u b).mpr ⟨rfl,rfl⟩
  obtain ⟨j,s,rfl,_,_,_,⟨_,_,_,⟨_,_,_,x,tail,_⟩,_,_⟩,_,_⟩ := r
  obtain ⟨_,_,_,⟨_,_,_,⟨_,_,_,y,rest,_⟩,_,_⟩,_,_⟩ := g
  obtain ⟨rfl,z⟩ := start_stamp bank x y
  intro q a
  rcases List.mem_cons.mp a with rfl|w
  · exact z
  exact loop_stamp bank tail rest q w


end
end FastLDMI.Audit.Mass
