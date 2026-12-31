import Rank2.OnlineLocal.Block

/-! There are two terminal cases, an occupied and a padded leaf.
Both execute the old tag initialization. One bit per leaf suffices
to charge formation of the recursive layout. -/
set_option autoImplicit false
namespace Rank2.OnlineLocal.Block
open Online
variable {m n h b w : ℕ} {W : Wire}

theorem occupied (hp : b < 2*m) :
    part m 0 b = Keys.Tree.leaf ((number m).symm ⟨b,hp⟩) := by
  rw [part,partition,dite_eq_left hp]

theorem padding (hp : ¬b < 2*m) :
    part m 0 b = Keys.Tree.null := by
  rw [part,partition,dite_eq_right hp]

def initBody (W : Wire) (n : ℕ) : EC (Keys.Tree.zeroNode (A:=W) n) 64 5 := by emit_ec

theorem init_floor (W : Wire) (m n h b : ℕ) :
    EC.Pays ((part m h b).init (A:=W) n) (2^h) := by
  induction h generalizing b with
  | zero =>
    by_cases hp : b < 2*m <;>
      [rw [occupied hp, Keys.Tree.init]; rw [padding hp, Keys.Tree.init]] <;> apply EC.Pays.right <;> intro K _ _ f x <;> exact le_rfl
  | succ h ih =>
    rw [full (show 2^(h+1)=_ from rfl),Keys.Tree.init,pow_succ,Nat.mul_two]
    apply EC.Pays.right
    intro K _ _ f x
    simp only [Code.run,Run.bind,Run.pure,Nat.add_zero]
    exact Nat.add_le_add (ih _ K f x) (ih _ K f x)

def initWork (W : Wire) (m n : ℕ) : (h b w : ℕ) → w=2^h →
    EC ((part m h b).init (A:=W) n) 64 (16*2^h-8)
  | 0,b,_,_ => by
    by_cases hp : b < 2*m <;>
      [rw [occupied hp, Keys.Tree.init]; rw [padding hp, Keys.Tree.init]] <;> exact ((initBody W n).pair (.flag false)).control.pad
  | h+1,b,w,hs => by
    rw [full hs,Keys.Tree.init]
    let l := initWork W m n h b (w/2) (half hs)
    let r := initWork W m n h (b+w/2) (w/2) (half hs)
    exact ((initBody W n).pair (l.pair r)).control.pad
      (by rw [pow_succ];have := Nat.two_pow_pos h;omega)

def initAt (W : Wire) (m n h b w : ℕ) (hs : w=2^h) :
    EC ((part m h b).init (A:=W) n) 80 0 :=
  (initWork W m n h b w hs).transfer (b:=0) (init_floor W m n h b) (by decide)
    (by rw [show 80-64=16 by decide];omega)

def init (W : Wire) (m n : ℕ) :
    EC ((tree m).init (A:=W) n) 80 (2*price (2*m)+1) := by
  let r := (root m).val
  have he : r.1 = levels m := by simp [r,root_value]
  have hs : r.2 = 2^r.1 := by simp [r,root_value]
  let z := initAt W m n r.1 0 r.2 hs
  change EC ((part m (levels m) 0).init (A:=W) n) 80 _
  rw [←he]
  exact (EC.charge _ (root_cost m) z).pad (by omega)

end Rank2.OnlineLocal.Block
