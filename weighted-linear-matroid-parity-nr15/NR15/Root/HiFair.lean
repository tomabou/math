import NR15.Root.HiDeep
import NR15.Cedar.Match

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 Finset
open scoped Classical

namespace Logbook
open NR53.Front NR53.Phys NR53.Branched NR53.Branched.Refill
open NR53.Repair.Actual NR15.Canopy NR15.Cedar
variable {F : Type} [Field F] [DecidableEq F] {n k l a b t s : ℕ}
  {i j : Fin n} {f g : Replace.Packet F}
  {p q : Pile F} {x y : Cabinet F}
local notation "P" => Old.area n f

open NR53.Phys.Bands
local notation "U" => Prod.fst f

open NR15.Ridge
local notation "Q" => Old.area n g
local notation "V" => Prod.fst g
variable {r d : ℕ}

open NR15.Vote NR53.Branched.Restitch
variable {z z' : Refill.File F}

theorem Coupled.difference (c : Coupled n f g k l)
    (p₀ : (P k).Nonempty) :
    (f.2.1.2 k).1 = (g.2.1.2 l).1 ∧
    (f.2.1.2 k).2.2.2.1.toNat = (g.2.1.2 l).2.2.2.1.toNat ∧
    ∀ i ∈ P k, f.2.2 k i.val = g.2.2 l i.val := by
  obtain ⟨i,h⟩ := p₀
  have e := c.data i h
  have p : (f.2.1.2 k).1 = (g.2.1.2 l).1 := congrArg (fun u : Entry F => u.1) e
  refine ⟨p,congrArg (fun a => a.2.1) e,?_⟩
  intro j m
  have q := congrArg (fun a => a.2.2) (c.data j m)
  simp only [item,p,sub_left_inj] at q
  exact q

theorem Coupled.facts (a₀ : Cedar.Legal n z.tape) (a₁ : Cedar.Legal n z'.tape)
    (u : Coupled n z.tape z'.tape k l) :
    Vote.Match z z' (Function.Embedding.refl (Fin n)) k l ∧ ∀ i : Fin n, Selected z' n l i →
      z.vectors k i.val = z'.vectors l i.val := by
  obtain ⟨i,j,_⟩ := a₀.named k u.left
  obtain ⟨e,c,s⟩ := u.difference ⟨i,j⟩
  have m := a₀.pos k u.left
  have w := a₁.pos l u.right
  refine ⟨⟨fun i => u.mem.symm,fun i _ => ⟨i,rfl⟩,fun i => ?_,?_⟩,fun i y => s i (u.mem.mpr y)⟩
  · change ((z.tape).2.1.2 k).1 = i.val ↔ ((z'.tape).2.1.2 l).1 = i.val
    rw [e]
  exact (Int.toNat_of_nonneg m.le).symm.trans
    ((congrArg Nat.cast c).trans (Int.toNat_of_nonneg w.le))

namespace Shadow
variable [NeZero n] (a₀ : Cedar.Legal n z.tape) (a₁ : Cedar.Legal n z'.tape)
  (h : Shadow n z.tape z'.tape d)
  (price : ∀ i : Fin n, d < count z.tape i (Prod.fst z.tape) → z.table.2 i.val = z'.table.2 i.val)
include a₀ a₁ h price

theorem sync (m : Pair n z.tape z'.tape d k l) : Vote.Sync z z' (Function.Embedding.refl (Fin n)) (Old.area n z'.tape l) k l := by
  refine h.braid.pair (I := Vote.Sync z z' (Function.Embedding.refl (Fin n)) (Old.area n z'.tape l))  (single (n:=n) (f:=z.tape) (g:=z'.tape) h) m (Vote.Sync.start (x:=z) (y:=z') (e:=(Function.Embedding.refl (Fin n))) (Z:=Old.area n z'.tape l) (fun _ _ q => q) ?_)
    (fun a t _ _ w v => v.left (t.trans m.2.left) w)
    (fun _ _ b s w v => v.right (s.trans m.2.right) w)
    (fun _ _ _ _ f _ v => v.step f.2.left f.2.right (f.2.facts a₀ a₁).1)
  intro i e
  apply price
  have u := m.2.mem.mpr e
  have := m.1.2 i u
  have := up u m.2.left
  change d < count z.tape i z.tape.1
  omega

theorem fair (r : Vote.Rated z n) (b : ∀ k < z.count, Narrow z n k) :
    Initial z' n (Used n z.tape z'.tape d) := by
  refine ⟨?_,?_,?_⟩
  · rintro _ ⟨_,c⟩;exact c.2.right
  · exact fun _ c _ t _ m y => h.lower c t m y
  rintro l ⟨k,w⟩
  obtain ⟨m,v⟩ := w.2.facts a₀ a₁
  have e := sync (z:=z) (z':=z') a₀ a₁ h price w
  have pin (j : Fin n) (g : (z'.flags l).1 = j.val) : j ∈ Old.area n z'.tape l := by
    obtain ⟨i,y,s⟩ := a₁.named l w.2.right
    exact (show i = j from Fin.ext (s.symm.trans g)) ▸ y
  constructor
  · intro j h i u q t
    apply (e.high (a:=i) (b₀:=j) u (pin j h)).mp
    apply r.wins k w.2.left _ ((m.pin j).mpr h) _ ((m.area i).mp u)
    · rw [e.price _ u,e.price _ (pin j h)]
      exact q
    exact (v i u).symm ▸ t
  intro j h i u q
  rw [← e.price i u,← e.price j (pin j h),← m.len]
  exact b k w.2.left _ ((m.pin j).mpr h) _ ((m.area i).mp u) ((v _ u).symm ▸ q)

end Shadow
end Logbook
end NR15.Root.High
