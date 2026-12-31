import Rank2.Online.Trace

/-! Executable implementations of continuation blocks. The runtime label
can be a compact representation. Its map to the logical label is erased. -/
set_option autoImplicit false
namespace Rank2.Online
open Large
variable {A B C : Wire} {I J α β : Type} {N c a b d : ℕ}

structure EF' (p : Flow A B α) (view : I → α) (c b : ℕ) where
  run : ∀ {K : Type} [Field K] [DecidableEq K],
    (K → ℕ) → Storage A K → Run (I × Storage B K)
  ok : ∀ {K : Type} [Field K] [DecidableEq K] {N : ℕ} (h : K → ℕ)
    {x : Storage A K} {y : A K}, Rep N A x y →
      ∃ z w, Trace p h y z (view (run h x).val.1) w (run h x).peak ∧
        Rep (N+w) B (run h x).val.2 z ∧ Credit N c b w (run h x).work
  same : ∀ {K : Type} [Field K] [DecidableEq K] (h g : K → ℕ) (x : Storage A K),
    Same (run h x) (run g x)

abbrev EF (p : Flow A B α) (c b : ℕ) := EF' p id c b

namespace EF'
variable {p q : Flow A B α} {view : I → α} {out : J → β}

theorem post {K : Type} [Field K] [DecidableEq K] {h : K → ℕ} {x : Storage A K}
    {y : A K} {z : B K} {i : α} {w t : ℕ}
    (e : EF' p view c b) (hx : Rep N A x y) (hp : Flow.Holds p h y z i w t) :
    view (e.run h x).val.1 = i ∧ Rep (N+w) B (e.run h x).val.2 z ∧
      Credit N c b w (e.run h x).work ∧ (e.run h x).peak ≤ t := by
  obtain ⟨s,u,htr,hr,hc⟩ := e.ok h hx
  obtain ⟨hi,rfl,hu,ht⟩ := htr.identify hp
  exact ⟨hi,hr.mono (by omega),
    hc.extend (Nat.add_le_add_right (Nat.mul_le_mul_left _ hu) _) (by omega),ht⟩

@[macro_inline] def mono (e : EF' p view c a) (hd : c ≤ d) (hb : a ≤ b) :
    EF' p view d b where
  run := e.run
  ok := by
    intro K _ _ N h x y hx
    obtain ⟨z,w,ht,hr,hc⟩ := e.ok h hx
    exact ⟨z,w,ht,hr,hc.mono hd hb⟩
  same := e.same

@[macro_inline] def ret (i : I) : EF' (Flow.ret (A:=A) (view i)) view c 1 where
  run _ x := .step (i,x) 8
  ok := fun h _ _ hx => ⟨_,0,Trace.ret _ _ h,hx,Credit.sm _ _ (show 8 ≤ 16384 by decide)⟩
  same := fun _ _ _ => .step

@[macro_inline] def exec {r : Code A B} (e : EC r c a) (i : I) :
    EF' (Flow.exec r (view i)) view c (a+1) where
  run h x := let t := e.run h x; ⟨(i,t.val),t.work+16,t.peak⟩
  ok := by
    intro K _ _ N h x y hx
    have ht := e.ok h hx
    refine ⟨_,_,?_,ht.rep,ht.paid.charge (show 16 ≤ 16384 by decide)⟩
    simp only [ht.peak]
    exact Trace.exec _ _ _ _
  same := fun h g x => ⟨congrArg (i,·) (e.same h g x).1,
    congrArg (·+16) (e.same h g x).2⟩

@[macro_inline] def note {r : Code A B} (e : EC r c a) (i : I) :
    EF' (Flow.note r (view i)) view c (a+1) where
  run h x := let t := e.run h x; ⟨(i,x),t.work+16,t.peak⟩
  ok := by
    intro K _ _ N h x y hx
    have ht := e.ok h hx
    refine ⟨y,_,?_,hx.mono (Nat.le_add_right ..),ht.paid.charge (show 16 ≤ 16384 by decide)⟩
    simp only [ht.peak]
    exact Trace.note _ _ _ _
  same := fun h g x => ⟨rfl,congrArg (·+16) (e.same h g x).2⟩

@[macro_inline] def bind {f : α → Flow B C β} (e : EF' p view c a)
    (k : ∀ i, EF' (f (view i)) out c b) : EF' (p.bind f) out c (a+b+1) where
  run h x := chain (e.run h x) (fun v => (k v.1).run h v.2)
  ok := by
    intro K _ _ N h x y hx
    obtain ⟨s,u,ht,hr,hc⟩ := e.ok h hx
    obtain ⟨t,v,ht',hr',hc'⟩ := (k (e.run h x).val.1).ok h hr
    refine ⟨t,u+v,ht.bind ht',hr'.mono (by omega),hc.join hc' le_rfl (by decide)⟩
  same := fun h g x => (e.same h g x).chain fun v => (k v.1).same h g v.2


@[macro_inline] def keep (e : EF' p view c a) : EF' p.keep view c (a+1) where
  run h x :=
    let r := e.run h x
    ⟨(r.val.1,(x,r.val.2)),r.work+16,r.peak⟩
  ok := by
    intro K _ _ N h x y hx
    obtain ⟨s,u,ht,hr,hc⟩ := e.ok h hx
    exact ⟨(y,s),u,ht.keep,(hx.mono (Nat.le_add_right ..)).pair hr,
      hc.charge (show 16 ≤ 16384 by decide)⟩
  same := fun h g x => ⟨congrArg (fun v => (v.1,(x,v.2))) (e.same h g x).1,
    congrArg (·+16) (e.same h g x).2⟩

@[macro_inline] def test {r : Code A Flag} (e : EC r c a) (f : Unit → EF' p view c b)
    (g : Unit → EF' q view c d) (hc : a+max b d+1 ≤ c := by decide) :
    EF' (Flow.test r p q) view c 0 where
  run h x := branch (e.run h x) (fun _ => (f ()).run h x) (fun _ => (g ()).run h x)
  ok := by
    intro K _ _ N h x y hx
    have he := e.ok h hx
    simp only [branch,chain,he.rep.addr]
    split
    · obtain ⟨s,u,ht,hr,hw⟩ := (f ()).ok h hx
      refine ⟨s,(r.run h y).work+(1+u),?_,hr.mono (by omega),he.paid.branch hw (by omega)⟩
      simp only [he.peak]
      apply Trace.test
      simp only [*,↓reduceIte]
    · obtain ⟨s,u,ht,hr,hw⟩ := (g ()).ok h hx
      refine ⟨s,(r.run h y).work+(1+u),?_,hr.mono (by omega),he.paid.branch hw (by omega)⟩
      simp only [he.peak]
      apply Trace.test
      simp only [*,Bool.false_eq_true,↓reduceIte]
  same := fun h g' x => (e.same h g' x).branch ((f ()).same h g' x) ((g ()).same h g' x)

@[macro_inline] def finish (e : EF' p view c a) : EC p.finish c (a+1) where
  run h x := let t := e.run h x; ⟨t.val.2,t.work+16,t.peak⟩
  ok := by
    intro K _ _ N h x y hx
    obtain ⟨s,u,ht,hr,hw⟩ := e.ok h hx
    rw [ht.finish]
    exact ⟨hr,rfl,hw.charge (show 16 ≤ 16384 by decide)⟩
  same := fun h g x => ⟨congrArg Prod.snd (e.same h g x).1,congrArg (·+16) (e.same h g x).2⟩

@[macro_inline] def route {f : α → Code B C} (e : EF' p view c a)
    (k : ∀ i, EC (f (view i)) c b) : EC (p.route f) c (a+b+1) where
  run h x := chain (e.run h x) (fun v => (k v.1).run h v.2)
  ok := by
    intro K _ _ N h x y hx
    obtain ⟨s,u,ht,hr,hc⟩ := e.ok h hx
    have hk := (k (e.run h x).val.1).ok h hr
    rw [ht.route]
    exact ⟨hk.rep.mono (by simp only [attach,Nat.add_assoc];exact le_rfl),
      congrArg (max _) hk.peak,hc.join hk.paid le_rfl (by decide)⟩
  same := fun h g x => (e.same h g x).chain fun v => (k v.1).same h g v.2

@[macro_inline] def map {f : α → β} (e : EF' p view c a) (g : I → J)
    (hg : ∀ i, out (g i) = f (view i)) : EF' (p.map f) out c (a+1) where
  run h x :=
    let r := e.run h x
    ⟨(g r.val.1,r.val.2),r.work+16,r.peak⟩
  ok := by
    intro K _ _ N h x y hx
    obtain ⟨s,u,ht,hr,hc⟩ := e.ok h hx
    refine ⟨s,u,?_,hr,hc.charge (show 16 ≤ 16384 by decide)⟩
    simpa only [Flow.map,Nat.add_zero,Nat.max_zero,hg] using
      (ht.bind (f:=fun i => Flow.ret (f i)) (Trace.ret _ _ _))
  same := fun h h' x => ⟨congrArg (fun v => (g v.1,v.2)) (e.same h h' x).1,
    congrArg (·+16) (e.same h h' x).2⟩

@[macro_inline] def ignoreOutput (e : EF' p view c a) : EF' p.ignoreOutput view c (a+1+2+1) :=
  e.keep.bind (fun i => EF'.exec EC.fst i)

end EF'

namespace EF

@[macro_inline] def ret (i : I) : EF (Flow.ret (A:=A) i) c 1 := EF'.ret (view:=id) i
@[macro_inline] def exec {r : Code A B} (e : EC r c a) (i : I) :
    EF (Flow.exec r i) c (a+1) := EF'.exec (view:=id) e i
@[macro_inline] def note {r : Code A B} (e : EC r c a) (i : I) :
    EF (Flow.note r i) c (a+1) := EF'.note (view:=id) e i

end EF
end Rank2.Online
