import Rank2.UniformForest.Request
import Rank2.Forest.OriginScan
import Rank2.Forest.SecondScan
import Rank2.Forest.ThirdScan

/-! Logical grid order coincides with cheap indexed sequences whenever
the physical keys distinguish the entries. -/
set_option autoImplicit false
namespace Rank2.UniformForest
open UniformDense (Post Same tick pass fill fillW fill_ok)
variable {α β : Type} {n m p q k t w b u : ℕ}


open Forest Online Circuit
namespace Queue
open Forest OnlineLocal

variable {A : Wire} {c : ℕ} {Y : Memory m p} {D : Sheet m}
    {K : Type} [Field K] [DecidableEq K] {h : K → ℕ}

variable {B W E : Support m} {i j : Fin m} {r : Road m}
    {q : Circuit.Reader A (Key m (Channel p) Unit)}
    {u : Code A (Forecast.Rows m)} {z : Sample A m (Fin p)}


open PairScan

variable {T : Forest.Tree B} {L : Lead m (Fin p)} {G : Guide m (Fin p)}
    {f g : Bank A Unit (Line m)} {a : Sample A m (Option (Fin p))}

variable {I J : Type} {iOrder : I → ℕ} {jOrder : J → ℕ}


namespace Stream

structure Sorted (s : Stream I) (k : I → ℕ) : Prop where
  strict : StrictMono (k ∘ s.get)
  onto : Function.Surjective s.get

variable {s : Stream I} {t : Stream J}

theorem Sorted.key (h : s.Sorted iOrder) : Function.Injective iOrder := by
  intro i j
  obtain ⟨a,rfl⟩ := h.onto i
  obtain ⟨b,rfl⟩ := h.onto j
  exact fun e => congrArg s.get (h.strict.injective e)

theorem Sorted.get (h : s.Sorted iOrder) : Function.Bijective s.get :=
  ⟨fun _ _ e => h.strict.injective (congrArg iOrder e), h.onto⟩

theorem Sorted.card [Fintype I] (h : s.Sorted iOrder) :
    s.size = Fintype.card I :=
  (Fintype.card_fin _).symm.trans (Fintype.card_congr (Equiv.ofBijective _ h.get))

theorem Sorted.serial_eq [Fintype I] (h : s.Sorted iOrder) :
    s.items = serial iOrder := by
  have hk := h.key
  have hc := h.card
  cases s with
  | mk n get =>
    change n = _ at hc
    subst n
    let e := Equiv.ofBijective get h.get

    have ex : ∃ f : Fin (Fintype.card I) ≃ I, StrictMono (iOrder ∘ f) :=
      ⟨e,h.strict⟩
    have he : StrictMono (iOrder ∘ get) := h.strict
    have hz : iOrder ∘ get = iOrder ∘ ex.choose := by
      rw [← he.range_inj_of_wellFoundedLT ex.choose_spec,Set.range_comp,Set.range_comp,
        ex.choose.surjective.range_eq,(show Function.Surjective get from h.onto).range_eq]
    have hv : get = (ex.choose : _ → I) := funext fun i => hk (congrFun hz i)
    rw [serial,dite_eq_left ex]
    exact congrArg List.ofFn hv

def plane (s : Stream I) (t : Stream J) : Stream (I × J) :=
  ⟨s.size*t.size,fun i => (s.get i.divNat, t.get i.modNat)⟩

theorem items_plane (s : Stream I) (t : Stream J) :
    (s.plane t).items = s.items ×ˢ t.items := by
  unfold plane items
  change List.ofFn _ = List.flatMap (fun i => List.map (Prod.mk i) (List.ofFn t.get))
    (List.ofFn s.get)
  rw [List.ofFn_mul,List.flatMap_def,List.map_ofFn]
  congr 2
  funext i
  simp only [Function.comp_apply,List.map_ofFn]
  congr 1
  funext j
  simp only [Function.comp_apply]

  let k : Fin (s.size*t.size) := ⟨i.val*t.size+j.val, by
    apply Nat.lt_of_lt_of_le _ (Nat.mul_le_mul_right _ i.isLt)
    rw [Nat.succ_mul]
    exact Nat.add_lt_add_left j.isLt _⟩
  have he : k = finProdFinEquiv (i,j) := by
    apply Fin.ext
    change i.val*t.size+j.val = j.val+t.size*i.val
    ac_rfl
  change (s.get (finProdFinEquiv.symm k).1,t.get (finProdFinEquiv.symm k).2) = _
  rw [he,Equiv.symm_apply_apply]

end Stream
end Queue
end Rank2.UniformForest
