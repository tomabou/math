import FastLDMI.Audit.History.Run

/-! # The price history cannot be chosen to fit a putative bound -/

open Finset LDMI Sum
namespace FastLDMI.Audit.History
open Scaling Numeric Numeric.Dispatch Numeric.Entry Numeric.Entry.StorageOps Numeric.Entry.Code
  Global Tier.Install Tier.Service Tier.Tail

set_option synthInstance.maxSize 1500

variable {m i : ℕ} {K : Type} [Field K] [DecidableEq K]
    {p : Global.Bank m i K} {v : Vouchers} {k : Global.Prices}
    {b c : Fin i → ℤ} {P : Entry.Canopy (Fin m) (Fin i) K}
    {y : Dual.Result m i (Global.Slot m i K)}
    {h : 0 < m} {W t : ℕ}

open Scaling.Driver
variable {A : Dual.Instance i K} {u z : StageAt m i K}
    {a : Arg (Dual.Instance i K) i} {j : Page p} {l : List (Page p)}
variable {z' : StageAt m i K} {j' : Page p} {l' : List (Page p)}
  {t' : ℕ} {y' : Dual.Result m i (Global.Slot m i K)}

variable (bank : Covered p v k)
include bank

theorem first_equal (g : (tagged h A j).first a y t)
    (r : (tagged h A j').first a y' t') : j = j' := by
  obtain ⟨_,_,_,_,_,u,x,_⟩ := g
  obtain ⟨_,_,_,_,_,v,y,_⟩ := r
  have m := ((Global.det h p).functional bank.det h).first u v
  exact unique bank (x.2.1.trans (m.1.trans y.2.1.symm)) (x.1.trans y.1.symm)

theorem next_equal {d : Arg (Dual.Instance i K) i × Dual.Result m i (Global.Slot m i K)}
    (g : (tagged h A j).next d y t) (r : (tagged h A j').next d y' t') :
    j = j' := by
  obtain ⟨c,e,_,_,_,_,_,u,a,x,_⟩ := g
  obtain ⟨b,f,_,_,_,_,_,v,l,y,_⟩ := r
  have eq : c = b := by
    ext i
    have s := congrFun (congrArg (fun x => x.2.2) (e.symm.trans f)) i
    simp only [incoming,Scaling.price] at s
    omega
  subst b
  obtain ⟨rfl,_⟩ := (Global.det h p).forest a l
  have m := ((Global.det h p).functional bank.det h).carry u v
  exact unique bank (x.2.1.trans (m.1.trans y.2.1.symm)) (x.1.trans y.1.symm)

theorem boot_equal (g : Dual.startTask (tagged h A j) a z t)
    (r : Dual.startTask (tagged h A j') a z' t') : j = j' ∧ z = z' := by
  obtain ⟨_,_,_,s,⟨_,_,⟨_,_,_,⟨rfl,rfl⟩,x,rfl⟩,rfl,rfl⟩,rfl⟩ := g
  obtain ⟨_,_,_,m,⟨_,_,⟨_,_,_,⟨rfl,rfl⟩,y,rfl⟩,rfl,rfl⟩,rfl⟩ := r
  have f : Task.Deterministic (Task.seq (prep (Dual.Instance i K) i)
      (Scaling.Driver.place (Dual.Instance i K) i)) := by
    apply Task.Deterministic.seq
    · exact Shield.prep_det
    exact Shield.place_det
  obtain ⟨rfl,_⟩ := f s m
  have b := ((Global.det h p).functional bank.det h).deterministic
  refine ⟨first_equal bank x y,?_⟩
  obtain ⟨rfl,_⟩ := b.1 ((untag j).1.map x) ((untag j').1.map y)
  rfl

theorem step_equal (g : advance (tagged h A j) u z t)
    (r : advance (tagged h A j') u z' t') : j = j' ∧ z = z' := by
  rcases g with ⟨_,_,_,⟨_,_,_,⟨rfl,rfl⟩,⟨_,_,⟨_,_,_,⟨rfl,rfl⟩,x,rfl⟩,rfl,rfl⟩,rfl⟩,
    ⟨rfl,rfl⟩,rfl⟩
  rcases r with ⟨_,_,_,⟨_,_,_,⟨rfl,rfl⟩,⟨_,_,⟨_,_,_,⟨rfl,rfl⟩,y,rfl⟩,rfl,rfl⟩,rfl⟩,
    ⟨rfl,rfl⟩,rfl⟩
  have b := ((Global.det h p).functional bank.det h).deterministic
  refine ⟨next_equal bank x y,?_⟩
  obtain ⟨rfl,_⟩ := b.2 ((untag j).2.map x) ((untag j').2.map y)
  rfl

theorem loop_equal (g : HistoryLoop h p A u z t l) (r : HistoryLoop h p A u z' t' l') :
    l = l' := by
  induction g generalizing z' t' l' with
  | stop u done =>
    cases r with
    | stop => rfl
    | step go => simp [done] at go
  | step go hit _ ih =>
    cases r with
    | stop _ done => simp [done] at go
    | step _ run tail =>
      obtain ⟨rfl,rfl⟩ := step_equal bank hit run
      exact congrArg _ (ih tail)

theorem canonical {answer answer' : Fin i → Bool}
    (g : Recorded h p A l a answer t) (r : Recorded h p A l' a answer' t') : l = l' := by
  obtain ⟨_,_,rfl,_,_,_,⟨_,_,_,⟨_,_,_,x,tail,_⟩,_,_⟩,_,_⟩ := g
  obtain ⟨_,_,rfl,_,_,_,⟨_,_,_,⟨_,_,_,y,rest,_⟩,_,_⟩,_,_⟩ := r
  obtain ⟨rfl,rfl⟩ := boot_equal bank x y
  exact congrArg _ (loop_equal bank tail rest)

end FastLDMI.Audit.History
