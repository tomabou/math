import WLMI.Random.Slice
import WLMI.Scaling.LayerDigitCost

/-! # Assembly of a sparse price-refinement pass -/
noncomputable section
namespace WLMI.Rapid
open Function Layer LV Model Model.Build
variable {K : Type} [Field K] [DecidableEq K] {m n r d k h l N T : ℕ}
  {D F : Tab K r n} {S : Pair K r n} {x y : Wt r} {w p q : Wt n}
  {i j u v : Fin r} {e f : Fin n} {R : Finset (Fin n)}

abbrev Desk (K : Type) (r n : ℕ) := Sparse.Thin K r n × Wt n
abbrev Input (K : Type) (r n N l : ℕ) := (Wt n × Bits N l) × Desk K r n
def Desk.cfg (v : Desk K r n) : Config K r n := (v.1.frame,v.2)
def Desk.base (v : Desk K r n) : Config K r n :=
  ((((v.1.A.1.A,v.1.names.1),(v.1.B.1.A,v.1.names.2)),v.1.2.1.2.1,
      v.1.U,v.1.V,v.1.C),v.2)

def rebuild (z : Desk K r n) (xy : Prices r) (p' : Wt n) : Desk K r n :=
  let V := newKey xy.2 z.1.Y z.1.V
  ((z.1.1,(z.1.names,xy,newRow n V (newKey z.1.X xy.1 z.1.U),newRow n V V),
    newCol z.1.names.2 V (newKey z.2 p' z.1.C)),p')

def renewDesk (z : Desk K r n) (xy : Prices r) :=
  rebuild z xy (reprice z.1.pair.1.1 xy.1 z.2)

def shell (x : Sparse.Packs K r n) (v : Config K r n) : Desk K r n :=
  ((x,((v.tab.1.2,v.tab.2.2),(v.X,v.Y),v.A,v.B),v.C),v.2)

def rebuildCode : Build K (fun z : Desk K r n × Prices r × Wt n =>
    rebuild z.1 z.2.1 z.2.2) (800+r*(400+r*240)+n*(160+r*420)) := by
  apply Build.limit
  · apply (Build.equal (f := fun z : Desk K r n × Prices r × Wt n =>
      shell z.1.1.1 (reset (z.1.base,z.2))))
    · apply Build.seq (q := (show Build K (fun z : Sparse.Packs K r n × Config K r n =>
        shell z.1 z.2) 120 from by
        apply Build.limit
        · unfold shell Config.tab Config.X Config.Y Config.A Config.B Config.C; scalar
        · decide))
        (f := fun z : Desk K r n × Prices r × Wt n => (z.1.1.1,reset (z.1.base,z.2)))
      apply pair
      · scalar
      · apply Build.seq (q := resetCode)
          (f := fun z : Desk K r n × Prices r × Wt n => (z.1.base,z.2))
        unfold Desk.base Sparse.Thin.U Sparse.Thin.V Sparse.Thin.C Sparse.Thin.names
          Sparse.Thin.A Sparse.Thin.B Delay.Box.A
        scalar
    · intro z; rfl
  · omega

structure Kit (K : Type) [Field K] [DecidableEq K] (r n N h k l : ℕ) where
  size : n+r ≤ N
  cap : n+r+r < 2^k
  blue : Half.Kit K r n (Half.width r) N h l
  put : Conga.Inserter blue k (k+1)
  row : Near.Oracle K (Half.width r) r N h l
  trees : Sparse.Kit K r n h l

def kit (hr : 0 < r) (hn : r ≤ n) (hd : n+r+r < 2^k) (hs : (k+1)*2^k ≤ N)
    (hh : N ≤ 2^h) (l : ℕ) : Kit K r n N h k l := by
  have hm : n+r ≤ N := le_trans (show n+r ≤ 2^k by omega)
    ((Nat.le_mul_of_pos_left _ (by omega)).trans hs)
  let D : Half.Kit K r n (Half.width r) N h l :=
    Conga.device (by omega) hm (hm.trans hh)
  exact ⟨hm,hd,D,Conga.inserter D k (k+1) (by omega) hs hh,
    Near.oracle hr (by omega) (by omega),Sparse.kit hr hn (by omega) l⟩

variable (J : Kit K r n N h k l) {z : Desk K r n}
abbrev Packed (K : Type) (r n N l : ℕ) := Half.Raw K r n (Half.width r) N l
abbrev Given (K : Type) (r n N l : ℕ) := Desk K r n × Packed K r n N l

def feed (w : Wt n) (z : Desk K r n) :=
  Half.data z.1.pair (Half.factors z.1) z.1.X z.1.Y z.2 (dualR w z.2)

def setup (a : Input K r n N l) : Given K r n N l :=
  (a.2,feed a.1.1 a.2,a.1.2)

def setupFee (n r : ℕ) := 150+n*40+2100000*n*r
def setupCode (hr : 0 < r) (hn : r ≤ n) :
    Build K (@setup K _ n r l N) (setupFee n r) := by
  apply Build.limit
  · unfold setup feed Half.data
    apply pair
    · scalar
    · apply pair
      · apply pair
        · apply pair
          · unfold Sparse.Thin.X Sparse.Thin.Y; scalar
          · exact pair (atom .snd).proj₂ ((pair (atom .fst).proj₁ (atom .snd).proj₂).seq compCode)
        · apply pair
          · exact (atom .snd).proj₁.seq (Half.factorsCode hr hn)
          · dsimp only [Sparse.Thin.pair,Sparse.Thin.names]; scalar
      · scalar
  · unfold setupFee; omega

abbrev After (K : Type) (r n N l : ℕ) := Given K r n N l × Option (Prices r)

def used (v : Given K r n N l) (xy : Prices r) :=
  rebuild v.1 xy (Half.renew J.row v.2.2 v.2.1.2.1.1 xy.1 v.1.2)

def patch (z : After K r n N l) := used J z.1 (z.2.getD z.1.2.1.1.1)

def resetFee (n r h l : ℕ) :=
  1000+r*(400+r*240)+n*(160+r*420)+Half.renewFee r n (Half.width r) h l

def patchCode : Build K (patch J) (resetFee n r h l) := by
  apply Build.limit
  · apply Build.seq (q := rebuildCode) (f := fun z : After K r n N l =>
      (z.1.1,z.2.getD z.1.2.1.1.1,Half.renew J.row z.1.2.2 z.1.2.1.2.1.1
        (z.2.getD z.1.2.1.1.1).1 z.1.1.2))
    apply pair
    · scalar
    · apply pair
      · scalar
      · apply Build.seq (q := Half.renewCode J.row) (f := fun z : After K r n N l =>
          (z.1.2.2,z.1.2.1.2.1.1,(z.2.getD z.1.2.1.1.1).1,z.1.1.2))
        scalar
  · unfold resetFee; omega

end WLMI.Rapid
