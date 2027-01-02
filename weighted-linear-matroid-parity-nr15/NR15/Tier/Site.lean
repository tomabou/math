import NR15.Root.Split
import NR15.Tier.Deal
import NR15.Tier.SectorCount

/-! Restriction of the global computed form to one top component. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Deal
open NR53 NR53.Phys NR53.Skew Classical Matrix Finset NR53.Front
open NR53.Phys.Bands NR53.Phys.Bands.Level
open NR15.Tier.Wire.Reader (run Computed Source)
variable {F : Type} [Field F] [DecidableEq F] {x : Hand F} {n : ℕ}
  {X : Cabinet F} {ρ : Fin n → Fin n} {j : Fin n} {f : Axis x ↪ Fin n}
  {C Y : Matrix (Fin n) (Fin n) F} {u W : Fin n → Fin n → F}

/-- A hand sees the whole directory, its own display, and just the
internal contacts used to enter the signed problem. -/
structure LocalView (x : Hand F) (X : Cabinet F) (f : Axis x ↪ Fin n) : Prop where
  file : Deal.file x = Print.file X
  map : Deal.map x = (run X).2.1
  view : ∀ i k, Wire.Reader.exposed (Deal.map x) (Q x) (f i).val (f k).val =
    Wire.Reader.exposed (run X).2.1 (run X).2.2.1 (f i).val (f k).val
  kernel : ∀ i k, (f i).val < count X → K x (f i).val (f k).val =
    (run X).2.2.2 (f i).val (f k).val

theorem LocalView.all (v : fields x = run X) : LocalView x X f :=
  ⟨congrArg Prod.fst v,congrArg (fun y => y.2.1) v,
   fun _ _ => by rw [Deal.map,Q,v],fun _ _ _ => by rw [K,v]⟩

structure Site (x : Hand F) (X : Cabinet F) (ρ : Fin n → Fin n) (j : Fin n)
    (f : Axis x ↪ Fin n) : Prop where
  view : LocalView x X f
  root : Deal.root x = j.val
  home : currentPin n X j = j
  original : ∀ i, i ∈ Set.range f ↔ currentPin n X i = j
  address : ∀ i, axisAt x (number x i).val = (f i).val
  side : ∀ i, Front.paint n X.1.1 (f i) = basisSide (selected x) i
  paired : ∀ i k, ρ (f i) = ρ (f k) ↔ i.1 = k.1
  fees : ∀ i, leafPrice n X (f (i,false)) + leafPrice n X (f (i,true)) =
    if i ∈ selected x then -(2*(input x).weight i) else 2*(input x).weight i

abbrev chart (x : Hand F) : NR53.Mat F (rows x) (pairs x) := (input x).matrix
namespace Site
variable (a : Site x X ρ j f)
include a

theorem member (i : Axis x) : currentPin n X (f i) = j := (a.original _).mp ⟨i,rfl⟩

theorem side_iff (i : Axis x) :
    Level.row X n (f i) = true ↔ i.1 ∈ selected x := by
  have v := a.side i
  unfold basisSide at v
  change (if Level.row X n (f i) then (1:ℤ) else -1) = _ at v
  split_ifs at v <;> first | omega | tauto

theorem total :
    (Bands.rows (Level.row X n) (fiber (currentPin n X) j)).card = Deal.rows x := by
  let b := fun i : ↥(selected x) × Bool => f (Ledger.leg _ i)
  have m : Bands.rows (Level.row X n) (fiber (currentPin n X) j) = univ.image b := by
    ext i
    rw [in_rows,mem_image]
    constructor
    · rintro ⟨m,t⟩
      obtain ⟨q,rfl⟩ := (a.original i).mpr m
      exact ⟨(⟨q.1,(a.side_iff q).mp t⟩,q.2),mem_univ _,rfl⟩
    rintro ⟨q,_,rfl⟩
    exact ⟨a.member _,(a.side_iff _).mpr q.1.property⟩
  have b' : Function.Injective b := f.injective.comp (Ledger.leg_inj _)
  rw [m,card_image_of_injective _ b',card_univ,Fintype.card_prod,Fintype.card_bool,
    Fintype.card_coe,selected_count,Nat.mul_comm]

theorem sat (l : ∀ i k, ρ i = ρ k → currentPin n X i = currentPin n X k)
    (B : Selection (pairs x)) : Board.Saturated ρ (f '' exchanged (selected x) B) := by
  suffices h : ∀ i k, ρ i = ρ k → i ∈ f '' exchanged (selected x) B →
      k ∈ f '' exchanged (selected x) B from
    fun i k e => ⟨h _ _ e,h _ _ e.symm⟩
  rintro _ k e ⟨i,m,rfl⟩
  obtain ⟨r,rfl⟩ := (a.original k).mpr ((l _ _ e).symm.trans (a.member _))
  have s := (a.paired i r).mp e
  refine ⟨r,?_,rfl⟩
  simp only [exchanged,Set.mem_ofPred_eq,← s] at m ⊢
  exact m

theorem standard (b : Computed X ρ C u Y W) (e : ↥(selected x) × Bool ≃ Fin (rows x))
    (l : Roll.Lines e (number x)) :
    Ledger.Standard (chart x) (selected x) (Y.submatrix f f) e := by
  constructor
  · exact NR15.Root.Binary.restricted b.alt f
  · intro i k m
    change Y (f i) (f k) = 0
    by_contra h
    have g := b.opposite _ _ h
    unfold Wire.Reader.paint at g
    simp only [a.side,basisSide,m] at g
    split at g <;> omega
  · rintro ⟨i,t⟩
    funext k
    change (input x).matrix k (i.val,t) = _
    refine (matrix x k (i.val,t)).trans ?_
    rw [cell,← l i t,ite_eq_left (e (i,t)).isLt,Pi.basisFun_apply,Pi.single_apply]
    simp only [Fin.val_inj]
  intro i k y
  have d : ¬ (number x k).val < rows x := mt ((order x).front k.1 k.2).mp y
  have g : (f (Ledger.leg _ i)).val < count X :=
    row_iff.mp ((a.side_iff _).mpr i.1.property)
  refine (matrix x (e i) k).trans ?_
  rw [cell,ite_eq_right d]
  have z : (e i).val = (number x (Ledger.leg _ i)).val := l _ _
  rw [z,a.address,a.address]
  exact (a.view.kernel _ _ g).trans (b.output _ _ g)

end Site
end NR15.Tier.Deal
