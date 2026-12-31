import Rank2.UniformForest.GF
set_option autoImplicit false
namespace Rank2.Online
open Forest UniformForest
universe u v
variable {K : Type} [Field K] [DecidableEq K] {h : K → ℕ} {g : Gauge K}
    {A B C D : Wire} {I : Type u} {J : Type v} {V : I → Wire} {W : J → Wire}
    {α : Type 1} {β : Type 1} {view : α → I} {next : β → J}
    {i : I} {a : A K} {x : Storage A K}
    {w w' t t' b b' c c' N : ℕ} {p : Flow A V} {q : ∀ i, Flow (V i) W}



namespace GRun

def more (p : GRun α) (f : α → GRun β) : GRun β :=
  let q := f p.val
  ⟨q.val,p.work+q.work+16,max p.peak q.peak⟩

theorem same_more {p q : GRun α} {f g : α → GRun β} (h : Same p q)
    (hk : ∀ i, Same (f i) (g i)) : Same (more p f) (more q g) := by
  simp only [Same,GRun.more,h.1,h.2,(hk _).1,(hk _).2,and_self]

end GRun

namespace GF
@[macro_inline] def follow (e : GF p view c b)
    (k : ∀ z, GF (q (view z)) next c b') :
    GF (p.bind q) next c (b+b'+1) where
  run h x := GRun.more (e.run h x) fun
    | none => .pure none
    | some ⟨z,v⟩ => (k z).run h v
  ok := by
    intro K _ _ N h x y hx
    cases e.ok h hx with
    | fail hv hp hw =>
      simp only [GRun.more,hv,GRun.pure,Nat.add_zero,Nat.max_zero]
      exact .fail rfl (hp.failure q) ((hw.charge (show 16 ≤ 16384 by decide)).mono
        le_rfl (by omega))
    | @send w z v a hv hp hr hw =>
      simp only [GRun.more,hv]
      cases (k z).ok h hr with
      | fail ht hq hh => exact .fail ht (hp.bind hq) (hw.join hh)
      | send ht hq hs hh => exact .send ht (hp.bind hq) (hs.mono (by omega)) (hw.join hh)
  same := by
    intro K _ _ h g x
    apply GRun.same_more (e.same h g x)
    rintro (_|⟨z,v⟩)
    · exact ⟨rfl,rfl⟩
    exact (k z).same h g v



end GF
end Rank2.Online

