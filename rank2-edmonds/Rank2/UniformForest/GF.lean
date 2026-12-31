import Rank2.UniformForest.GFbase
import Rank2.OnlineLocal.Forest

/-! Bind calls the generator of the chosen continuation exactly once
and propagates a failure without inspecting any alternative labels.
Branch selection takes thunks to avoid constructing the unvisited arm. -/
set_option autoImplicit false
namespace Rank2.Online
open Forest UniformForest
universe u v
variable {K : Type} [Field K] [DecidableEq K] {h : K → ℕ} {g : Gauge K}
    {A B C D : Wire} {I : Type u} {J : Type v} {V : I → Wire} {W : J → Wire}
    {α : Type} {β : Type 1} {view : α → I} {next : β → J}
    {i : I} {a : A K} {x : Storage A K}
    {w w' t t' b b' c c' N : ℕ} {p : Flow A V} {q : ∀ i, Flow (V i) W}


namespace GF

@[macro_inline] def bind (e : FF' p view c b)
    (k : ∀ z, GF (q (view z)) next c b') :
    GF (p.bind q) next c (b+b'+1) where
  run h x := GRun.chain (e.run h x) fun
    | none => .pure none
    | some ⟨z,v⟩ => (k z).run h v
  ok := by
    intro K _ _ N h x y hx
    cases e.ok h hx with
    | fail hv hp hw =>
      simp only [GRun.chain,hv,GRun.pure,Nat.add_zero,Nat.max_zero]
      exact .fail rfl (hp.failure q) ((hw.charge (show 16 ≤ 16384 by decide)).mono
        le_rfl (by omega))
    | @send w z v a hv hp hr hw =>
      simp only [GRun.chain,hv]
      cases (k z).ok h hr with
      | fail ht hq hh => exact .fail ht (hp.bind hq) (hw.join hh)
      | send ht hq hs hh => exact .send ht (hp.bind hq) (hs.mono (by omega)) (hw.join hh)
  same := by
    intro K _ _ h g x
    apply GRun.same_chain (e.same h g x)
    rintro (_|⟨z,v⟩)
    · exact ⟨rfl,rfl⟩
    exact (k z).same h g v


section
variable {γ : Type} {δ : Type 1} {s : δ → I} {r : γ → J}
@[macro_inline] def finish (e : GF p s c b)
    (k : ∀ z, FF' (q (s z)) r c b') :
    FF' (p.bind q) r c (b+b'+1) where
  run h x := GRun.finish (e.run h x) fun
    | none => .pure none
    | some ⟨z,v⟩ => (k z).run h v
  ok := by
    intro K _ _ N h x y hx
    cases e.ok h hx with
    | fail hv hp hw =>
      simp only [GRun.finish,hv,Run.pure,Nat.add_zero,Nat.max_zero]
      exact .fail rfl (hp.failure q) ((hw.charge (show 16 ≤ 16384 by decide)).mono
        le_rfl (by omega))
    | @send w z v a hv hp hr hw =>
      simp only [GRun.finish,hv]
      cases (k z).ok h hr with
      | fail ht hq hh => exact .fail ht (hp.bind hq) (hw.join hh)
      | send ht hq hs hh => exact .send ht (hp.bind hq) (hs.mono (by omega)) (hw.join hh)
  same := by
    intro K _ _ h g x
    apply GRun.same_finish (e.same h g x)
    rintro (_|⟨z,v⟩)
    · exact ⟨rfl,rfl⟩
    exact (k z).same h g v


end


variable {s : β → I}
theorem tested {f : Flow A V} {r : Code A Flag}
    {u : Run Bool} {v : GRun (BigReply V s K)}
    (h₁ : Sim N c b Flag u (r.run h a))
    (h₂ : Physical N c b' h (if (r.run h a).val then p else f) a s v)
    :
    Physical N c (b+b'+1) h (Flow.branch r p f) a s
      ⟨v.val,u.work+v.work+16,max u.peak v.peak⟩ := by
  cases h₂ with
  | @fail w ht hp hw =>
    refine .fail ht (w:=(r.run h a).work+1+w) ?_ ?_
    · simp only [h₁.peak]
      exact Trace.branch r hp
    refine (h₁.paid.join hw (z := 16)).extend ?_ (by omega) le_rfl
    gcongr
    omega
  | @send w _ _ y ht hp hr hw =>
    refine .send ht (y:=y) (w:=(r.run h a).work+1+w) ?_ ?_ ?_
    · simp only [h₁.peak]
      exact Trace.branch r hp
    · exact hr.mono (by omega)
    refine (h₁.paid.join hw (z := 16)).extend ?_ (by omega) le_rfl
    gcongr
    omega

@[macro_inline] def branch {r : Code A Flag} {f : Flow A V}
    (e : EC r c t) (u : Unit → GF p s c b) (v : Unit → GF f s c b')
     :
    GF (Flow.branch r p f) s c (t+max b b'+1) where
  run h x := GRun.branch (e.run h x)
    (fun _ => (u ()).run h x) (fun _ => (v ()).run h x)
  ok := by
    intro K _ _ N h x y hx
    have ht := e.ok h hx
    simp only [GRun.branch,GRun.chain,ht.rep.addr]
    refine tested ht ?_
    split
    · exact ((u ()).ok h hx).mono le_rfl (le_max_left ..)
    exact ((v ()).ok h hx).mono le_rfl (le_max_right ..)
  same := fun h g x => GRun.same_branch (e.same h g x) ((u ()).same h g x) ((v ()).same h g x)

@[macro_inline] def charge (r : Run α) (hr : OnlineLocal.Charge r b) (e : GF p s c t) :
    GF p s c (t+b+1) where
  run h x := let t := e.run h x; ⟨t.val,t.work+r.work+16,max t.peak r.peak⟩
  ok := by
    intro K _ _ N h x y hx
    cases e.ok h hx with
    | fail hv ht hp => exact .fail hv (by simp only [hr.peak,Nat.max_zero,ht]) (hp.surcharge hr.work)
    | send hv ht hm hp =>
      exact .send hv (by simp only [hr.peak,Nat.max_zero,ht]) hm (hp.surcharge hr.work)
  same := fun h g x => ⟨(e.same h g x).1, by simp only [(e.same h g x).2]⟩

end GF
end Rank2.Online

