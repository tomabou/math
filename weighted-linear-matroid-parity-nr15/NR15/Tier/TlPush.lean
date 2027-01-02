import NR15.Tier.TlCoin
import NR15.Tier.SrShade
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Chamber.Vault
open NR53 Front Phys Classical
variable {F : Type} [Field F] {i j k n m h q l p t r a b : ℕ}
    {u v w : Pile F} {z : Agenda F} {count date : ℕ → ℕ}
    {sp : Spine F}
variable {c y : Store F} {s s' : Sheet} {f : Piece F} {x : Library F}
variable {α β : Bool × Pile F} {A : Data F} {B : MapData F}
  [DecidableEq F]
open NR53.Phys.Uncut NR15.Small.Screen

def fresh (c : Store F) (v : Pile F) :=
  put c v.1 v.2.1 (lone v.2.1 (item v (ht c)))

theorem Valid.fresh (e : Valid n q s c u) (l : Agrees n q s s') (d : Delta u v)
    (a : w.1 = v.1) (b : w.2.1 = v.2.1)
    (t : v.2.1 = u.2.1+1 → item w u.2.1 = item v u.2.1) :
    Valid n (q+1) s' (Vault.fresh c w) v := by
  rw [Vault.fresh,a,b,e.depth,put,e.depth]
  have g := d.incr
  have r := d.decr
  split
  next p =>
    apply append_valid e l p
    · exact fun j z => congrArg scalar (d.loose _ z (z.trans p)).symm
    intro i q f _ _
    rw [show i = u.2.1 by omega]
    exact (ite_eq_left p).trans (t (by omega))
  next p =>
    apply change_valid e l (by omega)
    exact fun j z => congrArg scalar (d.loose _ (by omega) z).symm

theorem Valid.thin (e : Valid n q s c u) : Valid n q s c (thinPile u) :=
  e.same ⟨rfl,rfl,fun _ _ => rfl⟩

theorem Valid.thick (e : Valid n q s c (thinPile u)) : Valid n q s c u :=
  e.same ⟨rfl,rfl,fun _ _ => rfl⟩

theorem no_pop (A : Data F) (B : MapData F) (k i : ℕ) (u : Pile F) :
    let v := Front.install (Front.blocked A B) A B k i u
    (afterPop v).2.1 = u.2.1+1 → v.1 = false := by
  simp only [Front.install]
  split
  · split <;> simp
  split
  · simp
  dsimp only [afterPop]
  split <;> simp [Pile.pop,Pile.resize]

end NR15.Chamber.Vault

