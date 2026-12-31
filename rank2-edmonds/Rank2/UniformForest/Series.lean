import Rank2.UniformForest.Pattern

/-! A sequential execution of selectors known to finish on all inputs. -/
set_option autoImplicit false
namespace Rank2.UniformForest
open UniformDense (Post Same tick pass fill fillW fill_ok filling put fill_same)
variable {α β : Type} {n m p q k t w b u : ℕ}

open Online Forest
variable {K : Type} [Field K] [DecidableEq K] {h : K → ℕ} {N c : ℕ}
    {A : Wire} {x : A K} {y : Storage A K}
    {I J : Type} {view : α → I} {i : I} {f : Select A I}
    {v : Run α}


namespace Names
theorem joined {γ : Type} {g : I → Select A J} {j : J} {t : Run β} {b' : ℕ}
    (hf : Names N c b h f x i v) (hg : Names N c b' h (g i) x j t)
    (out : Run γ) (ho : out.work ≤ v.work+t.work+16)
    (hp : out.peak = max v.peak t.peak) :
    Names N c (b+b'+1) h (f.bind g) x j out := by
  obtain ⟨w,h₁,hw⟩ := hf
  obtain ⟨n,h₂,hn⟩ := hg
  refine ⟨w+n,?_,?_⟩
  · rw [hp]
    exact h₁.bind h₂
  · exact ho.trans ((hw.plus hn).charge (show 16 ≤ 16384 by decide))


end Names

namespace Marks

@[macro_inline] def atom (a : α) (hi : view a = i) (hb : 1 ≤ b) :
    Marks (Flow.label (A:=A) i) view c b where
  run _ _ := .step a 32
  ok := by
    intro K _ _ N h x y hx
    rw [← hi]
    exact Names.label _ (show 32 ≤ 16384 by decide) rfl hb
  same _ _ _ := ⟨rfl,rfl⟩

@[macro_inline] def choose {p : Code A Flag} (a d : α) (e : EC p c b)
    (hc : b+1 ≤ c) :
    Marks (Flow.branch p (Flow.label a) (Flow.label d)) id c 1 where
  run h y := pick (e.run h y) a d
  ok := by
    intro K _ _ N h x y hx
    exact pick_ok a d (e.ok h hx) hc
  same h g y := pick_same (e.same h g y) a d

@[macro_inline] def chain {g : I → Select A J} {see : β → J} {b' : ℕ}
    (z : Marks f view c b) (a : ∀ i, Marks (g (view i)) see c b') :
    Marks (f.bind g) see c (b+b'+1) where
  run h y :=
    let q := z.run h y
    let t := (a q.val).run h y
    ⟨t.val,q.work+t.work+16,max q.peak t.peak⟩
  ok := by
    intro K _ _ N h x y hx
    exact (z.ok h hx).joined ((a (z.run h y).val).ok h hx) _ le_rfl rfl
  same := by
    intro K _ _ h g y
    have ht := (a (z.run g y).val).same h g y
    dsimp only [Online.Same]
    rw [(z.same h g y).1,ht.1,(z.same h g y).2,ht.2]
    exact ⟨rfl,rfl⟩

@[macro_inline] def pad (z : Marks f view c b) (hb : b ≤ w) : Marks f view c w where
  run := z.run
  ok := by
    intro K _ _ N h x y hx
    obtain ⟨w,hf,hh⟩ := z.ok h hx
    exact ⟨w,hf,hh.mono le_rfl hb⟩
  same := z.same

end Marks
end Rank2.UniformForest
