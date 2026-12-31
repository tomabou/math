import Rank2.OnlineSecant.Frame

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineSecant
open Online Online.Ordinal
open Forest Forest.Circuit Forest.Secant OnlineAssets OnlinePack
open UniformDense (fill Post fill_ok)
open UniformForest
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}

variable {s u v t p r : ℕ} {E : Engine d m (Channel p)} {Z : Code A (Point d)}
   {G : Node m I} {σ : I ↪ Fin m}

universe z₁ z₂
variable {α : Type z₁} {β : Type z₂}

def prepend (r : List β) : List β → OnlinePile.Parcel (List β)
  | [] => ⟨r,8⟩
  | i::l => let q := prepend r l; ⟨i::q.val,q.work+8⟩

theorem prepend_ok (r l : List β) :
    (prepend r l).val = l ++ r ∧ (prepend r l).work = 8*l.length+8 := by
  induction l with
  | nil => exact ⟨rfl,rfl⟩
  | cons i l ih =>
    simp only [prepend,ih.1,ih.2,List.cons_append,List.length_cons,true_and];omega

/-- `fee` covers a bounded expression constructor, independently of the scan
and of the actual number of writes to the returned list. -/
def write (f : α → List β) (fee : ℕ) : List α → OnlinePile.Parcel (List β)
  | [] => ⟨[],16⟩
  | i::l =>
    let q := write f fee l
    let z := prepend q.val (f i)
    ⟨z.val,q.work+z.work+fee+16⟩

theorem write_ok (f : α → List β) (fee : ℕ) (l : List α) :
    (write f fee l).val = l.flatMap f ∧ (write f fee l).work =
      8*(l.flatMap f).length+(fee+24)*l.length+16 := by
  induction l with
  | nil => simp [write]
  | cons i l ih =>
    simp only [write,(prepend_ok _ _).1,(prepend_ok _ _).2,ih.1,ih.2,List.flatMap_cons,
      List.length_append,List.length_cons,Nat.mul_succ,true_and]
    omega

def each (f : α → β) (fee : ℕ) := write (fun i => [f i]) fee

theorem each_ok (f : α → β) (fee : ℕ) (l : List α) :
    (each f fee l).val = l.map f ∧
    (each f fee l).work = (fee+32)*l.length+16 := by
  have h : l.flatMap (fun i => [f i]) = l.map f := by induction l <;> simp_all
  unfold each
  rw [(write_ok _ _ _).1,(write_ok _ _ _).2,h,List.length_map]
  exact ⟨rfl,by ring⟩

end Rank2.OnlineSecant

