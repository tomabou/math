import NR15.Tier.TkFly
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Chamber.Vault
open NR53 Front Phys Classical
variable {F : Type} [Field F] {i j k n m h q l p t r a b : ℕ}
    {u v w : Pile F} {z : Agenda F} {count date : ℕ → ℕ}
    {sp : Spine F}
variable {c y : Store F} {s s' : Sheet} {f : Piece F} {x : Library F}

def next (x : Library F) (date : ℕ → ℕ) (u : Mem (Store F)) : Library F :=
  ((extent x,rows x,rounds x+1),store (shelf x) (rounds x) date,tab (reset F) (extent x) u)

def later (x : Library F) (date : ℕ → ℕ) := store (shelf x) (rounds x) date

theorem later_ok (x : Library F) (date : ℕ → ℕ) : Agrees n (rounds x) (shelf x) (later x date) :=
  fun _ a _ _ => by rw [later,store,ite_eq_right a.ne]

theorem later_here (x : Library F) (date : ℕ → ℕ) : later x date (rounds x) = date :=
  store_same .. 

theorem Good.next {u v : Mem (Pile F)} {g : Mem (Store F)}
    (p : Good n a x u)
    (h : ∀ i < n, Valid n (rounds x+1) (later x date) (g i) (v i)) :
    Good n a (next x date g) v := by
  refine ⟨p.size,p.cut,?_⟩
  intro i m
  change Valid n (rounds x+1) (later x date) (tab _ (extent x) g i) _
  rw [tab_in _ _ (m.trans_eq p.size.symm)]
  exact h i m

theorem Good.same {u v : Mem (Pile F)} (p : Good n a x u)
    (h : ∀ i < n, SameScalars (u i) (v i)) :
    Good n a x v := ⟨p.size,p.cut,fun i m => (p.valid _ m).same (h i m)⟩

def emptyLib (F : Type) [Field F] (n a : ℕ) : Library F :=
  ((n,a,0),(fun _ _ => 0),fun _ => reset F)

theorem good_empty {u : Mem (Pile F)} (f : ∀ i < n, (u i).2.1 = 0)
    (g : ∀ i < n, (u i).1 = 0) : Good n a (emptyLib F n a) u :=
  ⟨rfl,rfl,fun i h => empty (f i h) (g i h)⟩

end NR15.Chamber.Vault
