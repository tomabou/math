import WLMI.Extension.ThreadPair
import WLMI.Extension.GuideGates
import WLMI.Uniformity.TwinGuides

/-! # Giving a vector carrier an auxiliary type instance

For instantiation of the syntax only. No operation of this instance
will be executed. `Cmd.plug` replaces every scalar instruction.
-/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Uniform
open Function Finset LV Model WLMI.Flag
variable {K : Type} [Field K] {r n m l d p a b t u j k : ℕ}
open Scalar

theorem carrier (T : Type) [Field T] (hd : 0 < d) : Nonempty (Field (Raw T d)) := by
  rcases finite_or_infinite T with h|h
  · obtain ⟨p,hp⟩ := CharP.exists T
    let _ : Fact p.Prime := ⟨CharP.char_is_prime T p⟩
    let _ : NeZero d := ⟨hd.ne'⟩
    let B := Module.finBasisOfFinrankEq T _ (FiniteField.finrank_extension T p d)
    exact ⟨B.equivFun.symm.toEquiv.field⟩
  · have hv : Cardinal.mk (Raw T d) = Cardinal.mk T := by
      rw [Cardinal.mk_arrow,Cardinal.mk_fin,Cardinal.lift_id,Cardinal.lift_id,
        Cardinal.power_natCast,Cardinal.power_nat_eq (Cardinal.aleph0_le_mk T) hd]
    obtain ⟨e⟩ := Cardinal.eq.mp hv
    exact ⟨e.field⟩

def shell (T : Type) [Field T] [DecidableEq T] (hd : 0 < d) : Twin.World :=
  @Twin.World.mk (Raw T d) (Classical.choice (carrier T hd)) inferInstance

end WLMI.Uniform
end

/-!
# Programs for a proposed equation on arrays

The putative multiplication is computed even when the equation does
not define a field. The checker will be run in the original field.
-/

noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Uniform
open Function Finset LV Model WLMI.Flag
variable {K : Type} [Field K] {r n m l d p a b t u j k : ℕ}
open Scalar Model.Build
variable [DecidableEq K] {X : Type}
variable {T E : Type} [Field T] [Field E] [Algebra T E] [DecidableEq T] {c : Ticket d}

def clearCode (d : ℕ) : Build K (fun _ : X => (0 : Raw K d)) (10*(d+1)) :=
  (table (atom .kzero)).limit (by omega)

def diffCode (d : ℕ) : Build K (fun x : Raw K d × Raw K d => x.1-x.2) (1+d*40) := by
  apply Build.limit
  · apply table; simp only [Pi.sub_apply]; scalar
  · ring_nf; omega

def nullCode (d : ℕ) : Build K (fun x : Raw K d => Reduce.every fun i => decide (x i = 0))
    (10+d*50) := by
  apply Build.limit
  · apply Reduce.everyCode; exact isZero (Build.read (atom .fst) (atom .snd))
  · omega

def symbols (K : Type) [Field K] (d l : ℕ) : Fin l → Raw K d :=
  fun i j => if j.val = i.val then 1 else 0

def symbolsCode (d l : ℕ) :
    Build K (fun _ : X => symbols K d l) (100*(d+1)*(l+1)) := by
  apply Build.limit
  · unfold symbols
    apply table; apply table
    exact Build.cond (nEq ((atom .snd).seq (atom .val)) ((atom .fst).proj₂.seq (atom .val)))
      (atom .kone) (atom .kzero)
  · norm_num; ring_nf; omega

def mapTable (d : ℕ) (A : Tab K r n) : Tab (Raw K d) r n :=
  fun i j => inject d (A i j)

def mapTableCode (d : ℕ) :
    Build K (mapTable (K:=K) (r:=r) (n:=n) d) (200*(n+1)*(r+1)*(d+1)^2) := by
  apply Build.limit
  · unfold mapTable
    apply table
    apply table
    exact (Build.read (Build.read (atom .fst).proj₁ (atom .fst).proj₂) (atom .snd)).seq (injectCode d)
  · ring_nf; omega

def record (d l : ℕ) (v : WLMI.Input K r n) : Skin.Final.WithAlphabet (Raw K d) r n l :=
  (symbols K d l,mapTable d v.1,mapTable d v.2.1,v.2.2)

def recordCode (d l : ℕ) :
    Build K (record (K:=K) (r:=r) (n:=n) d l)
      (600*(n+1)*(r+1)*(d+1)^2*(l+1)) := by
  apply Build.limit
  · exact pair (symbolsCode d l) (pair ((atom .fst).seq (mapTableCode d))
      (pair ((atom .snd).proj₁.seq (mapTableCode d)) (atom .snd).proj₂))
  · ring_nf; omega

mirror_code WLMI.Uniform.clearCode
mirror_code WLMI.Uniform.diffCode
mirror_code WLMI.Uniform.nullCode
mirror_code WLMI.Uniform.symbolsCode
mirror_code WLMI.Uniform.mapTableCode
mirror_code WLMI.Uniform.recordCode

end WLMI.Uniform
end

/-! # A successful equation gives genuine field arithmetic -/

noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Uniform
open Function Finset LV Model WLMI.Flag
variable {K : Type} [Field K] {r n m l d p a b t u j k : ℕ}
open Scalar Model.Build
variable [DecidableEq K] {X : Type}
variable {T E : Type} [Field T] [Field E] [Algebra T E] [DecidableEq T] {c : Ticket d}

namespace Generator
variable [NeZero d] (g : Generator T E c)

theorem map_eq (A : Tab T r n) :
    mapTable d A = convert (inclusion g.b) A := by
  funext i j
  exact g.inject_eq (A i j)

theorem record_eq (hl : l ≤ d) (x : WLMI.Input T r n) :
    record d l x = (letters g.b hl,convertInput (inclusion g.b) x) := by
  unfold record convertInput
  rw [g.map_eq,g.map_eq]
  refine Prod.ext ?_ rfl
  change symbols T d l = letters g.b hl
  funext i j
  simp only [symbols,letters,single,store,← Fin.val_inj,Fin.val_castLE]

end Generator

end WLMI.Uniform
end

/-! # A single candidate routine for every scalar type -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Uniform
open Function Finset LV Model WLMI.Flag
variable {K : Type} [Field K] {r n m l d p a b t u j k : ℕ}
open Scalar Model.Build
variable [DecidableEq K] {X : Type}
variable {T E : Type} [Field T] [Field E] [Algebra T E] [DecidableEq T] {c : Ticket d}

open Skin.Final
variable {L : Type} [Field L] [DecidableEq L]

structure Book (r n l b t : ℕ) where
  get : ∀ o : Twin.World, Candidate o.El r n l b t
  joint : coherent% get

variable (B : Book r n l b t)

abbrev inRel (r n : ℕ) (R : Twin.Link K L) : Twin.Link (WLMI.Input K r n) (WLMI.Input L r n) :=
  Twin.pair (Twin.vec (Fin r) (Twin.vec (Fin n) R))
    (Twin.pair (Twin.vec (Fin r) (Twin.vec (Fin n) R)) (Twin.vec (Fin n) Twin.same))

abbrev signRel (n : ℕ) : Twin.Link (SignedPrice n) (SignedPrice n) :=
  Twin.pair (Twin.vec (Fin n) Twin.same) (Twin.vec (Color (Fin n)) Twin.same)

theorem sign_eq {x y : SignedPrice n} (h : signRel n x y) : x = y :=
  Prod.ext (funext h.1) (funext h.2)

theorem related (ι : K →+* L) (x : WLMI.Input K r n) :
    inRel r n (Twin.graph ι) x (convertInput ι x) :=
  ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ => rfl⟩

end WLMI.Uniform
end

/-! # Sampling the defining relation over the input field

The only source of randomness here is 3d² independent fair bits.
The map to bounded natural numbers is used in the probability proof.
The program itself repeatedly doubles field elements.
-/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Uniform
open Function Finset LV Model WLMI.Flag
variable {K : Type} [Field K] {r n m l d p a b t u j k : ℕ}
open Scalar Model.Build
variable [DecidableEq K] {X : Type}
variable {T E : Type} [Field T] [Field E] [Algebra T E] [DecidableEq T] {c : Ticket d}

open Skin.Final
variable {L : Type} [Field L] [DecidableEq L]

open Gauss

abbrev Roll (d : ℕ) := LV.Bits (3*d) d

def numEquiv (l : ℕ) : Word l ≃ Fin (2^l) :=
  Equiv.ofBijective (fun v => ⟨numeral v,numeral_lt v⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ he => numeral_injective _ (congrArg Fin.val he),
        (word_card l).trans (Fintype.card_fin _).symm⟩)

def ticket (d : ℕ) : Roll d ≃ Ticket d := Equiv.piCongrRight fun _ => numEquiv (3*d)

theorem roll_mass [Fact p.Prime] (hd : d.Prime) (hp : p < 2^d) :
    Fintype.card (Roll d) ≤ 4*d*mass (fun z => Good p (ticket d z)) := by
  rw [mass_equiv (ticket d),Fintype.card_congr (ticket d)]
  simp only [Equiv.apply_symm_apply]
  exact enough_tickets hd hp

def adjustCode : Build K (@adjust K _) 90 := by
  apply Build.limit
  · let two : Build K (fun _ : K => (1:K)+1) 7 := kadd (atom .kone) (atom .kone)
    apply (Build.cond (p := fun _ : K => (1:K)+1 = 0) (isZero two) (atom .copy)
      (kadd (kmul (kadd two two) (atom .copy)) two)).equal
    intro x
    simp only [adjust, one_add_one_eq_two]
    split_ifs <;> ring
  · norm_num

def matrix (v : Raw K d) : Sq K d :=
  Matrix.of fun i j => if j.val+1=d then adjust (v i) else if i.val=j.val+1 then 1 else 0

def matrixCode (d : ℕ) :
    Build K (@matrix K _ d) (500*(d+1)^2) := by
  apply Build.limit
  · unfold matrix
    apply fill
    simp only [Matrix.of_apply]
    apply Build.cond
    · exact nEq (nadd ((atom .snd).seq (atom .val)) (atom .oneNat)) (natural d)
    · exact (Build.read (atom .fst).proj₁ (atom .fst).proj₂).seq adjustCode
    · exact Build.cond (nEq ((atom .fst).proj₂.seq (atom .val))
        (nadd ((atom .snd).seq (atom .val)) (atom .oneNat))) (atom .kone) (atom .kzero)
  · norm_num; ring_nf; omega

def equationCode (d : ℕ) :
    Build K (fun z : Roll d => companion K (ticket d z)) (2000*(d+1)^2) := by
  apply Build.limit
  · apply (((pair (radixCode (3*d)) (atom .copy)).seq drawCode).seq (matrixCode d)).equal
    intro x
    ext i j
    simp only [matrix,companion,Matrix.of_apply,comp_apply,radix_read]
    rfl
  · ring_nf; omega

mirror_code WLMI.Uniform.adjustCode
mirror_code WLMI.Uniform.matrixCode
mirror_code WLMI.Uniform.equationCode

end WLMI.Uniform
end

/-! # Completeness of the vector implementation on a good ticket -/

noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Uniform
open Function Finset LV Model WLMI.Flag
variable {K : Type} [Field K] {r n m l d p a b t u j k : ℕ}
open Scalar Model.Build
variable [DecidableEq K] {X : Type}
variable {T E : Type} [Field T] [Field E] [Algebra T E] [DecidableEq T] {c : Ticket d}

open Skin.Final
variable {L : Type} [Field L] [DecidableEq L]

theorem forward (ι : K →+* L) {v : WLMI.Input K r n} {y : SignedPrice n}
    (h : Claim v y) : Claim (convertInput ι v) y := by
  unfold Claim convertInput
  simp only [mapped]
  exact ⟨(origin ι _ _).mpr h.live,h.price,fun i e he => h.dom i e ((origin ι _ _).mp he)⟩

theorem reflect_coordinates (ι : K →+* L) {A : Tab K r n} {f : Fin r → Fin n}
    (h : Reduce.Coordinates (convert ι A) f) : Reduce.Coordinates A f := by
  intro i j
  apply ι.injective
  simpa only [convert,apply_ite ι,map_zero,map_one] using h i j

end WLMI.Uniform
end

/-! # Array arithmetic with a companion matrix supplied at runtime -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Uniform
open Function Finset LV Model WLMI.Flag
variable {K : Type} [Field K] {r n m l d p a b t u j k : ℕ}
open Scalar Model.Build
variable [DecidableEq K] {X : Type}
variable {T E : Type} [Field T] [Field E] [Algebra T E] [DecidableEq T] {c : Ticket d}

open Skin.Final
variable {L : Type} [Field L] [DecidableEq L]

open Gauss

def act (M : Sq K d) (v : Raw K d) : Sq K d :=
  Matrix.of fun i j => produce (fun x => (x,M.mulVec x)) d v j i

def actCode (d : ℕ) :
    Build K (fun z : Sq K d × Raw K d => act z.1 z.2) (300*(d+1)^6) := by
  have tr : Build K (fun z : Tab K d d => Matrix.of fun i j => z j i)
      (1+d*(4+d*40)) := by
    apply Build.limit
    · apply fill; simp only [Matrix.of_apply]; scalar
    · ring_nf; omega
  apply Build.limit
  · exact (Build.emit (X:=Sq K d × Raw K d) (g:=fun z x => (x,z.1.mulVec x)) d (atom .snd)
      (pair (atom .snd) ((pair (atom .fst).proj₁ (atom .snd)).seq Delay.leftVec))).seq tr
  · ring_nf; omega

def timesCode (d : ℕ) :
    Build K (fun z : Sq K d × Raw K d × Raw K d => (act z.1 z.2.1).mulVec z.2.2)
      (500*(d+1)^6) :=
  ((pair ((pair (atom .fst) (atom .snd).proj₁).seq (actCode d))
    (atom .snd).proj₂).seq Delay.leftVec).limit (by ring_nf; omega)

def invertCode (R : Rect K d d t) :
    Build K (fun z : Sq K d × Raw K d => ((act z.1 z.2)⁻¹).mulVec (unit K d))
      (2000*(d+1)^6+t) :=
  ((pair ((actCode d).seq (WLMI.Flag.invCode R)) (unitCode d)).seq Delay.leftVec).limit
    (by ring_nf; omega)

def dynamic (R : Rect K d d t) : Param K (Raw K d) (Sq K d) :=
  ⟨(clearCode d).program,(unitCode d).program,.seq (.atom .snd) Delay.vplus.program,
    .seq (.atom .snd) (diffCode d).program,(timesCode d).program,(invertCode R).program,
    .seq (.atom .snd) (nullCode d).program⟩

mirror_code WLMI.Uniform.actCode
mirror_code WLMI.Uniform.timesCode
mirror_code WLMI.Uniform.invertCode
mirror_code WLMI.Uniform.dynamic

namespace Generator
variable [NeZero d] (g : Generator T E c)

theorem dynamic_spec (R : Rect T d d t) (h : 2000*(d+1)^6+t < u) :
    Param.Spec (L:=FieldVec g.b) (dynamic R) u (companion T c) := by
  have hr : 4 ≤ u := by ring_nf at h; omega
  refine ⟨hr,?_,?_,?_,?_,?_,?_,?_⟩
  · intro X x
    have he := (zeroGate (b:=g.b)).spec (companion T c,x)
    exact ⟨he.1,he.2.trans (by ring_nf at h ⊢; omega)⟩
  · intro X x
    have he := (unitCode (T:=T) d).spec (companion T c,x)
    exact ⟨he.1.trans g.unit_eq,he.2.trans (by ring_nf at h ⊢; omega)⟩
  · intro x y
    have he := (addGate (b:=g.b)).spec (x,y)
    exact ⟨he.1,(Nat.add_le_add_left he.2 1).trans (by ring_nf at h ⊢; omega)⟩
  · intro x y
    have he := (subGate (b:=g.b)).spec (x,y)
    exact ⟨he.1,(Nat.add_le_add_left he.2 1).trans (by ring_nf at h ⊢; omega)⟩
  · intro x y
    have he := (timesCode d).spec (companion T c,load x,load y)
    exact ⟨he.1.trans (g.multiply_eq x y),he.2.trans (by ring_nf at h ⊢; omega)⟩
  · intro x
    have he := (invertCode R).spec (companion T c,load x)
    exact ⟨he.1.trans (g.reciprocal_eq x),he.2.trans (by omega)⟩
  · intro x
    have he := (testGate (b:=g.b)).spec x
    exact ⟨he.1,(Nat.add_le_add_left he.2 1).trans (by ring_nf at h ⊢; omega)⟩

end Generator

end WLMI.Uniform
end

/-! # A trial using a fresh random defining equation

The field instance on the array type is used to instantiate the syntax.
The final command executes only arithmetic over its input field.
-/

noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Uniform
open Function Finset LV Model WLMI.Flag
variable {K : Type} [Field K] {r n m l d p a b t u j k : ℕ}
open Scalar Model.Build
variable [DecidableEq K] {X : Type}
variable {T E : Type} [Field T] [Field E] [Algebra T E] [DecidableEq T] {c : Ticket d}

open Skin.Final
variable {L : Type} [Field L] [DecidableEq L]

def prepareFee (r n d l : ℕ) :=
  600*(n+1)*(r+1)*(d+1)^2*(l+1)+2000*(d+1)^2+10

def prepareCode (d l : ℕ) :
    Build K (fun v : WLMI.Input K r n × Roll d =>
      (record d l v.1,companion K (ticket d v.2))) (prepareFee r n d l) :=
  (pair ((atom .fst).seq (recordCode d l)) ((atom .snd).seq (equationCode d))).limit
    (by unfold prepareFee; omega)

mirror_code WLMI.Uniform.prepareCode

variable (B : Book r n l b t)

def rollBody (Q : MM.Square) (hd : 0 < d) (f : Field (Raw K d)) (e : DecidableEq (Raw K d)) :
    Jet K (WLMI.Input K r n × Roll d) (SignedPrice n) :=
  let o := @Twin.World.mk (Raw K d) f e
  (Twin.pass (A:=o.El)
    (dynamic (Gauss.fast (a:=2) (d:=1) Q (by decide) hd le_rfl le_rfl))
    (rate Q l) (B.get o).jet).input (prepareCode d l)

abbrev rollRel (d : ℕ) : Twin.Link (Roll d) (Roll d) :=
  Twin.vec (Fin d) (Twin.vec (Fin (3*d)) Twin.same)

theorem roll_paired (Q : MM.Square) (hd : 0 < d) (R : Twin.Link K L)
    (f : Field (Raw K d)) (e : DecidableEq (Raw K d))
    (f' : Field (Raw L d)) (e' : DecidableEq (Raw L d)) :
    Twin.Joint R (Twin.pair (inRel r n R) (rollRel d)) (signRel n)
      (rollBody B Q hd f e) (rollBody B Q hd f' e') := by
  have hg := Twin.Proofs.WLMI.Uniform.dynamic R _ _
    (Twin.Proofs.WLMI.Gauss.fast R (a:=2) (d:=1) Q (by decide) hd le_rfl le_rfl)
  have hf := (B.joint (@Twin.World.mk (Raw K d) f e) (@Twin.World.mk (Raw L d) f' e')
    (Twin.vec (Fin d) R)).choose
  exact Twin.Proofs.WLMI.LV.Jet.input R _ _ _ _ _ (hf.pass hg (rate Q l)) _ _
    (Twin.Proofs.WLMI.Uniform.prepareCode R d l)

def rollTrial (Q : MM.Square) (hd : 0 < d) :
    Jet K (WLMI.Input K r n × Roll d) (SignedPrice n) :=
  rollBody B Q hd (shell K hd).scalar (shell K hd).zeroTest

theorem roll_cost (Q : MM.Square) (hd : 0 < d) :
    (rollTrial (K:=K) B Q hd).cost ≤ t :=
  (B.get (shell K hd)).cost

set_option linter.dupNamespace false in
set_option linter.defProp false in
def _root_.WLMI.Twin.Proofs.WLMI.Uniform.rollTrial {K parallel_K : Type}
    (evidence_K : Twin.Link K parallel_K) [Field K] [parallel_f : Field parallel_K]
    {r n l d b t : ℕ} [DecidableEq K] [parallel_d : DecidableEq parallel_K]
    (B : Book r n l b t) (Q : MM.Square) (hd : 0 < d) :=
  roll_paired B Q hd evidence_K (shell K hd).scalar (shell K hd).zeroTest
    (shell parallel_K hd).scalar (shell parallel_K hd).zeroTest

def rollTime (r n d l u t : ℕ) := prepareFee r n d l+(pace u*t+7)+3

theorem roll_good [NeZero d] {z : Roll d} (g : Generator T E (ticket d z))
    (Q : MM.Square) (hd : 0 < d) (hl : l ≤ d) (hh : d ≤ 2*l) (hl' : 0 < l)
    {x : WLMI.Input T r n} {f : Fin r → Fin n}
    (ha : Reduce.Coordinates x.1 f) (hb : Reduce.Coordinates x.2.1 f) :
    (rollBody B Q hd (K:=T) (inferInstanceAs (Field (FieldVec g.b)))
      (inferInstanceAs (DecidableEq (FieldVec g.b)))).Gives l (x,z) b
      (rollTime r n d l (rate Q l) t) (Claim x) := by
  let R := Gauss.fast (a:=2) (d:=1) (K:=T) Q (by decide) hd le_rfl le_rfl
  have hu : 2000*(d+1)^6+Rapid.reduction Q d < rate Q l := by
    have h := allowance Q hd hh
    ring_nf at h ⊢; omega
  let C := B.get (Twin.world (FieldVec g.b))
  have he := C.good (letters g.b hl) (convertInput (inclusion g.b) x) f (Scalar.unique hl)
    (coord (inclusion g.b) ha) (coord (inclusion g.b) hb)
  have hp := Twin.passed (g.dynamic_spec R hu) he
  rw [← g.record_eq hl x] at hp
  have hi := Jet.Gives.input (x:=(x,z)) (prepareCode d l) hp
  exact hi.weaken (fun _ hy => Skin.Final.back (inclusion g.b) hy) le_rfl le_rfl

theorem roll_embedded [NeZero d] {z : Roll d} (g : Generator T E (ticket d z))
    (Q : MM.Square) (hd : 0 < d) (hl : l ≤ d) (hh : d ≤ 2*l) (hl' : 0 < l) (ι : T →+* K)
    {x : WLMI.Input T r n} {f : Fin r → Fin n}
    (ha : Reduce.Coordinates (convert ι x.1) f) (hb : Reduce.Coordinates (convert ι x.2.1) f) :
    (rollTrial B Q hd).Gives l (convertInput ι x,z) b
      (rollTime r n d l (rate Q l) t) (Claim (convertInput ι x)) := by
  have he := roll_good B g Q hd hl hh hl' (reflect_coordinates ι ha) (reflect_coordinates ι hb)
  exact Twin.Joint.gives ι (x:=(x,z)) (y:=(convertInput ι x,z))
    (roll_paired B Q hd (Twin.graph ι) _ _ (shell K hd).scalar (shell K hd).zeroTest)
    ⟨related ι x,fun _ _ => rfl⟩ he (fun _ _ hy h => sign_eq hy ▸ forward ι h)

end WLMI.Uniform
end
