import NR15.Mast.Traversal

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Mast

open NR53 NR53.Skew NR53.Skew.Hubs NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Fold Matrix Finset
open NR53.Phys NR53.Front NR53.Phys.Bands NR53.Phys.Reader NR53.Phys.Reader.Collect
open NR53.Branched.Rescan.Period
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n r t : ℕ}
  {p s π : Fin n → ℤ} {h h' : Fin n → Pile F} {i j k : Fin n} {L S : Set (Fin n)}
  {d : Plate F n} {P : FamilyOut F (Fin n)} {a : Fin n → Fin n} {x : Cabinet F}
  {z : Roll.Layer F} {T : Fin n → FamilyOut F (Fin n)} {b₀ : Replace.Packet F} {e : ℕ}

open Roll
theorem base (q : Roll.Shows (Roll.layer x) s p (piles n x) a) (k : Fin n) :
    At x 0 (piles n x) (part a k) k := by
  refine ⟨?_,fun _ _ => Pile.Same.refl _⟩
  ext i
  rw [Level.cell,Set.mem_setOf_eq,and_iff_right (Nat.zero_le _)]
  change a i = k ↔ (Roll.layer x).1.2.1 i.val = k.val
  rw [q.head,Fin.val_inj]

theorem record (c : Level.Sound n x) (o : Bound.Broad n x)
    (t : ∀ i, TrueDepth (piles n x i)) (e : ∀ i, i ∈ L ↔ a i ∈ L)
    (d : ∀ i ∉ L, (piles n x i).2.1 = 0) (m : ∀ i, a (a i) = a i)
    (q : Roll.Shows (Roll.layer x) s p (piles n x) a)
    (y : ∀ k ∈ centers a L, Shelf s p (piles n x) k (part a k) (T k)) :
    ∃ xs, Branched.Reduce.Stack n (extract (Roll.layer x)) xs ∧ Plain xs := by
  have f (k) (_ : k ∈ centers a L) : Past (piles n x) (startPrices (piles n x) a p) p k (part a k) := by
    intro i h'
    rw [startPrices,show a i = k from h']
    exact ⟨t _,rfl⟩
  have v : Covers (Roll.layer x) a p (piles n x) (centers a L) := by
    refine ⟨q.size,fun i _ => q.head i,fun i _ => q.price i,fun i _ => q.saved i,?_⟩
    intro i b
    rw [(q.saved _).height]
    exact d _ (fun h => b ⟨(e _).mp h,m i⟩)
  obtain ⟨xs,g,r⟩ := traverse (b₀:=Collect.start (Roll.layer x)) c o v y (fun k _ => base q k)
    f (Nat.lt_succ_self _)
  have j := g.length
  change 0+xs.length = (extract (Roll.layer x)).1 at j
  rw [Nat.zero_add] at j
  exact ⟨xs,⟨j.symm,g.has _ (.refl _)⟩,r⟩


end NR15.Mast
