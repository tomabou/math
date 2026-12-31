import Rank2.UniformForest.Sequence

/-! A branch may synthesize a memory layout, which lives in Type 1.
Large labels are only used internally, and the continuation returns
to a small output type. -/
set_option autoImplicit false
namespace Rank2.Online
open Forest UniformForest

structure GRun (α : Type 1) where
  val : α
  work : ℕ
  peak : ℕ

namespace GRun
variable {I : Type} {J : Type 1}

def pure (a : J) : GRun J := ⟨a, 0, 0⟩
def step (a : J) (work : ℕ := 1) (peak : ℕ := 0) : GRun J := ⟨a, work, peak⟩

def Same (p q : GRun J) := p.val = q.val ∧ p.work = q.work

def chain (p : Run I) (f : I → GRun J) : GRun J :=
  let q := f p.val
  ⟨q.val,p.work+q.work+16,max p.peak q.peak⟩

def finish (p : GRun J) (f : J → Run I) : Run I :=
  let q := f p.val
  ⟨q.val,p.work+q.work+16,max p.peak q.peak⟩

theorem same_chain {p q : Run I} {f g : I → GRun J} (h : Online.Same p q)
    (hk : ∀ i, Same (f i) (g i)) : Same (chain p f) (chain q g) := by
  simp only [Same,GRun.chain,h.1,h.2,(hk _).1,(hk _).2,and_self]

theorem same_finish {p q : GRun J} {f g : J → Run I} (h : Same p q)
    (hk : ∀ i, Online.Same (f i) (g i)) : Online.Same (finish p f) (finish q g) := by
  simp only [Online.Same,finish,h.1,h.2,(hk _).1,(hk _).2,and_self]

def branch (t : Run Bool) (u v : Unit → GRun J) : GRun J :=
  chain t fun f => if f then u () else v ()

theorem same_branch {s t : Run Bool} {u v u' v' : Unit → GRun J}
    (h : Online.Same s t) (h₁ : Same (u ()) (u' ())) (h₂ : Same (v ()) (v' ())) :
    Same (branch s u v) (branch t u' v') :=
  same_chain h (fun f => by cases f;exact h₂;exact h₁)

end GRun

universe u v
variable {K : Type} [Field K] [DecidableEq K] {h : K → ℕ} {g : Gauge K}
    {A B C D : Wire} {I : Type u} {J : Type v} {V : I → Wire} {W : J → Wire}
    {α β : Type 1} {view : α → I} {next : β → J}
    {i : I} {a : A K} {x : Storage A K}
    {w w' t t' b b' c c' N : ℕ} {p : Flow A V} {q : ∀ i, Flow (V i) W}


abbrev BigReply (V : I → Wire) (view : α → I) (K : Type) :=
  Option ((z : α) × Storage (V (view z)) K)

inductive Physical (N c b : ℕ) (h : K → ℕ) (p : Flow A V) (a : A K)
    (view : α → I) (r : GRun (BigReply V view K)) : Prop where
  | fail {w : ℕ} (result : r.val = none) (path : Trace h p a w r.peak .fail)
      (paid : Credit N c b w r.work)
  | send {w : ℕ} {z : α} {v : Storage (V (view z)) K} {y : V (view z) K}
      (result : r.val = some ⟨z,v⟩) (path : Trace h p a w r.peak (.send (view z) y))
      (rep : Rep (N+w) (V (view z)) v y) (paid : Credit N c b w r.work)

namespace Physical
variable {r : GRun (BigReply V view K)}

theorem mono (hp : Physical N c b h p a view r) (hc : c ≤ c') (hb : b ≤ b') :
    Physical N c' b' h p a view r := by
  cases hp with
  | fail hv ht hw => exact .fail hv ht (hw.mono hc hb)
  | send hv ht hx hw => exact .send hv ht hx (hw.mono hc hb)

end Physical

structure GF (p : Flow A V) (view : α → I) (c b : ℕ) where
  run : ∀ {K : Type} [Field K] [DecidableEq K], (K → ℕ) → Storage A K → GRun (BigReply V view K)
  ok : ∀ {K : Type} [Field K] [DecidableEq K] {N : ℕ} (h : K → ℕ)
    {x : Storage A K} {y : A K}, Rep N A x y → Physical N c b h p y view (run h x)
  same : ∀ {K : Type} [Field K] [DecidableEq K] (h g : K → ℕ) (x : Storage A K),
    GRun.Same (run h x) (run g x)

namespace GF

@[macro_inline] def mono (e : GF p view c b) (hc : c ≤ c') (hb : b ≤ b') :
    GF p view c' b' where
  run := e.run
  ok := fun h _ _ hx => (e.ok h hx).mono hc hb
  same := e.same

@[macro_inline] def fail : GF (Flow.fail (A:=A) (V:=V)) view c 1 where
  run _ _ := .step none 8
  ok := fun h _ y _ => .fail rfl (Trace.fail h y) (Credit.sm _ _ (show 8 ≤ 16384 by decide))
  same := fun _ _ _ => ⟨rfl,rfl⟩

@[macro_inline] def send (z : α) {q : Code A (V (view z))} (e : EC q c b) :
    GF (Flow.send (V:=V) (view z) q) view c (b+1) where
  run h x :=
    let t := e.run h x
    ⟨some ⟨z,t.val⟩,t.work+16,t.peak⟩
  ok := by
    intro K _ _ N h x y hx
    have he := e.ok h hx
    refine .send (z:=z) rfl ?_ he.rep (he.paid.charge (show 16 ≤ 16384 by decide))
    simp only [he.peak]
    exact Trace.send h y _ _
  same := by
    intro K _ _ h g x
    simp only [GRun.Same,(e.same h g x).1,(e.same h g x).2,and_self]

@[macro_inline] def label (z : α) :
    GF (Flow.label (A:=A) (view z)) view c 2 :=
  send z EC.arg

@[macro_inline] def after {f : Flow B V} {q : Code A B}
    (u : EC q c b) (v : GF f view c b') :
    GF (Flow.after q f) view c (b+b'+1) where
  run h x := GRun.chain (u.run h x) (v.run h)
  ok := by
    intro K _ _ N h x y hx
    have hu := u.ok h hx
    cases v.ok h hu.rep with
    | fail hv hp hw =>
      refine .fail hv ?_ (hu.paid.join hw)
      simp only [GRun.chain,hu.peak]
      exact Trace.after q hp
    | send hv hp hr hw =>
      refine .send hv ?_ (hr.mono (by omega)) (hu.paid.join hw)
      simp only [GRun.chain,hu.peak]
      exact Trace.after q hp
  same := fun h g x => GRun.same_chain (u.same h g x) (v.same h g)

@[macro_inline] def keep {f : Flow (Both A B) V} {q : Code A B}
    (u : EC q c b) (v : GF f view c b') :
    GF (Flow.keep q f) view c (1+b+1+b'+1) := after (EC.pair EC.arg u) v

end GF
end Rank2.Online

