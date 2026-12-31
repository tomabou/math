import Rank2.UniformForest.BalancedBuild

set_option autoImplicit false
namespace Rank2.UniformForest.Balanced
open Forest Forest.Vault Online

variable {I R : Type} {L G : I → Type} {V : I → Wire}
    {A : Wire} {l : List I} {view : R → I} {γ : ∀ i, G i → L i}
    {f : ∀ i, Flow A (fun _ : L i => V i)}
    {c b n h : ℕ}


variable {B C : Wire}

@[macro_inline] def first {p : Code A B} (e : EC p c b) :
    EC (Code.seq (Code.fst (B:=C)) p) c (b+1) where
  run h x := let t := e.run h x.1; ⟨t.val,t.work+96,t.peak⟩
  ok := by
    intro K _ _ N h x y hx
    rw [Code.run,Code.run]
    simp only [Run.bind,Run.pure,Nat.zero_add,Nat.zero_max]
    exact (e.ok h hx.1).tick
  same := fun h g x => ⟨(e.same h g x.1).1,congrArg (·+96) (e.same h g x.1).2⟩

@[macro_inline] def second {p : Code A B} (e : EC p c b) :
    EC (Code.seq (Code.snd (A:=C)) p) c (b+1) where
  run h x := let t := e.run h x.2; ⟨t.val,t.work+96,t.peak⟩
  ok := by
    intro K _ _ N h x y hx
    rw [Code.run,Code.run]
    simp only [Run.bind,Run.pure,Nat.zero_add,Nat.zero_max]
    exact (e.ok h hx.2).tick
  same := fun h g x => ⟨(e.same h g x.2).1,congrArg (·+96) (e.same h g x.2).2⟩


theorem alone {i : I} (he : l.length ≤ 2^0) (hi : i ∈ l) : l=[i] := by
  match l with
  | [] => simp at hi
  | [_] => simp at hi;rw [hi]
  | _::_::_ => simp at he

@[macro_inline] def here (A : Wire) (V : I → Wire) (he : l.length ≤ 2^0)
    (i : I) (hi : i ∈ l) :
    EC (path A V 0 l he i hi) c 1 := by
  let P := fun l : List I => ∀ he : l.length ≤ 2^0, ∀ hi : i ∈ l,
    EC (path A V 0 l he i hi) c 1
  exact Eq.mp (congrArg P (alone he hi).symm)
    (fun he hi => EC.fst.relabel (path_one A V i he hi).symm) he hi

@[macro_inline] def nextPath (A : Wire) (V : I → Wire)
    (s : Slice view l) (he : l.length ≤ 2^(h+1)) (r : R)
    (hr : view r ∈ l)
    (left : ∀ e : view r ∈ earlier l, EC (path A V h _ (bound₁ he) _ e) c (h+1))
    (right : ∀ e : view r ∈ later l, EC (path A V h _ (bound₂ he) _ e) c (h+1)) :
    EC (path A V (h+1) _ he (view r) hr) c (h+1+1) := by
  by_cases hs : s.slot r < s.off+s.size/2
  · have hh := (s.front_iff hr).mpr hs
    rw [path,dite_eq_left hh]
    exact first (left hh)
  have hh := mt (s.front_iff hr).mp hs
  rw [path,dite_eq_right hh]
  exact second (right (rest hr hh))

abbrev Reader (A : Wire) (V : I → Wire) (view : R → I)
    (r : R) (c h : ℕ) (l : List I) :=
  Slice view l → ∀ he : l.length ≤ 2^h, ∀ hr : view r ∈ l,
    EC (path A V h l he _ hr) c (h+1)

@[macro_inline] def access (A : Wire) (V : I → Wire)
    (r : R) (c h : ℕ) : Reader A V view r c h l :=
  Guard.call (P:=Reader A V view r c h)
    (descend (P:=fun t => ∀ g : Guard (List I), Reader A V view r c t g.spec)
      (fun _ _ _ he hr => here A V he _ hr)
      (fun t ih g s he hr =>
        nextPath A V s he r hr
          (Guard.call (P:=Reader A V view r c t) (ih ()) (earlier g.spec) s.front (bound₁ he))
          (Guard.call (P:=Reader A V view r c t) (ih ()) (later g.spec) s.back (bound₂ he))) h) l

end Rank2.UniformForest.Balanced
