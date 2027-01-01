import WLMI.Distances.CongaTower

/-! # Binary carries, with no work on higher levels when the first bin is empty -/
noncomputable section
namespace WLMI.Conga
open Function Near Delay LV
variable {K X : Type} [Field K] {m n b d k t l h S : ℕ}
variable {g : Cloud K d m} {v : Flags m} {a : Bag K X d b} {x : Red K X d}
  {t₀ t₁ : Book K X d m} {i j : Fin m} {P : Red K X d → Prop}
open Model Model.Build
variable [DecidableEq K]
variable (J : Device K X d m S h l)

abbrev AddIn (k b : ℕ) := Shared J × Packed J k b × Bag K X d b
abbrev CarryIn (k b : ℕ) := AddIn J (k+1) b × Bag K X d b × Table J

def install (k b : ℕ) (R : Oracle K d b S h l) (x : AddIn J (k+1) b) :
    Packed J (k+1) b := (Option.some (x.2.2,make J R x.1 x.2.2),x.2.1.2)

def pass (k b : ℕ) (x : CarryIn J k b) : AddIn J k (b+b) :=
  (x.1.1,x.1.2.1.2,append x.1.2.2 x.2.1)

def installCode (k b : ℕ) (R : Oracle K d b S h l) (hb : 0 < b) :
    Build K (install J k b R) (50+b*(10*unitFee d h l)) := by
  apply Build.limit
  · exact pair (Build.some (pair (atom .snd).proj₂
      ((pair (atom .fst) (atom .snd).proj₂).seq (makeCode J R hb))))
      (atom .snd).proj₁.proj₂
  · omega

def passCode (k b : ℕ) : Build K (pass J k b) (50+100*b) := by
  apply Build.limit
  · exact pair (atom .fst).proj₁ (pair (atom .fst).proj₂.proj₁.proj₂
      ((pair (atom .fst).proj₂.proj₂ (atom .snd).proj₁).seq appendCode))
  · omega

def levelFee (d h l : ℕ) := 12*unitFee d h l
def danger (m S : ℕ) := S*(2*m+2*S)

structure Inserter (k b : ℕ) where
  code : Cmd K (AddIn J k b) (Packed J k b)
  spec : ∀ (g : Cloud K d m) (v : Flags m) (z : History K X d m k b) (a : Bag K X d b),
    Likely (fun w : Bits S l =>
      let out := code.run (share J w g v,pack J k b z,a)
      out.1 = pack J k b (add g v k b z a) ∧ out.2 ≤ visited k b z*levelFee d h l) (danger m S)

theorem enough (hb : 0 < b) : 200+100*b+b*(10*unitFee d h l) ≤ b*levelFee d h l := by
  unfold levelFee unitFee
  ring_nf; omega

def stop (hb : 0 < b) : Inserter J 0 b where
  code := .seq (.atom .snd) (.atom .fst)
  spec := by
    intro g v z a
    apply certain
    intro w
    exact ⟨rfl,le_trans (show 1+1 ≤ 200+100*b+b*(10*unitFee d h l) by omega) (enough hb)⟩

def grow (hb : 0 < b) (hs : b ≤ S) (R : Oracle K d b S h l) (P : Inserter J k (b+b)) :
    Inserter J (k+1) b where
  code := .option (.seq (.seq (.atom .snd) (.atom .fst)) (.atom .fst))
    (installCode J k b R hb).program
    (.pair (.atom .nil) (.seq (passCode J k b).program P.code))
  spec := by
    intro g v z a
    rcases z with ⟨c,z⟩
    have hu := enough (h := h) (l := l) (d := d) hb
    cases c with
    | none =>
      apply ((make_ok J R g v a).loosen (show b*(2*m+2*b) ≤ danger m S by
        unfold danger; gcongr)).map
      intro w hw
      obtain ⟨he,ht⟩ := (installCode J k b R hb).spec
        (share J w g v,pack J (k+1) b (none,z),a)
      simp only [install,hw,pack,Option.map_none] at he
      simp only [pack,Option.map_none] at ht
      simp only [pack,Cmd.run,Atom.ticks,addCost,Option.map_none,he,add,Option.map_some,
        visited,Option.isSome_none,Bool.false_eq_true,ite_false,add_zero]
      exact ⟨rfl,by omega⟩
    | some c =>
      apply (P.spec g v z (append a c.1)).map
      intro w hw
      obtain ⟨he,ht⟩ := (passCode J k b).spec
        ((share J w g v,pack J (k+1) b (Option.some c,z),a),c.1,rep J c.2)
      simp only [pass,pack,Option.map_some] at he
      simp only [pack,Option.map_some] at ht
      simp only [pack,Cmd.run,Atom.ticks,addCost,Option.map_none,he,add,Option.map_some,
        visited,Option.isSome_some,ite_true,hw.1]
      refine ⟨rfl,?_⟩
      have hh := hw.2
      rw [add_mul]; omega

def inserter (k b : ℕ) (hb : 0 < b) (hs : b*2^k ≤ S) (hh : S ≤ 2^h) :
    Inserter J k b := by
  induction k generalizing b with
  | zero => exact stop J hb
  | succ k ih =>
    have hl := (Nat.le_mul_of_pos_right b (show 0 < 2^(k+1) by positivity)).trans hs
    apply grow J hb hl (oracle hb hl (hl.trans hh))
    exact ih _ (by omega) (by rw [pow_succ] at hs; exact le_trans (le_of_eq (by ring)) hs)

end WLMI.Conga
end

/-! # One operation on the whole collection -/
noncomputable section
namespace WLMI.Conga
open Function Near Delay LV
variable {K X : Type} [Field K] {m n b d k t l h S : ℕ}
variable {g : Cloud K d m} {v : Flags m} {a : Bag K X d b} {x : Red K X d}
  {t₀ t₁ : Book K X d m} {i j : Fin m} {P : Red K X d → Prop}
open Model Model.Build
variable [DecidableEq K]
variable (J : Device K X d m S h l)

abbrev Set (k : ℕ) := Shared J × Packed J k (k+1)
abbrev ActionIn (k : ℕ) := Set J k × Event K X d m
abbrev Change (k : ℕ) := AddIn J k (k+1)

def encode (k : ℕ) (g : Cloud K d m) (v : Flags m) (z : Queue K X d m k) (w : Bits S l) :
    Set J k := (share J w g v,pack J k (k+1) z)

def close (s : Shared J) (y : Option (Fin m)) : Shared J :=
  match y with
  | none => s
  | Option.some j => (s.1,s.2.1,J.blue.erase s.2.2.1 j,s.2.2.2)

def prepare (k : ℕ) (x : ActionIn J k) : Change J k :=
  (close J x.1.1 x.2.2,purge J x.2.2 k (k+1) x.1.2,batched J k x.2 x.1.2)

theorem prepare_eq (k : ℕ) (g : Cloud K d m) (v : Flags m) (z : Queue K X d m k)
    (w : Bits S l) (u : Event K X d m) :
    prepare J k (encode J k g v z w,u) =
      (share J w g (restrict v u.2),pack J k (k+1) (flush u.2 k (k+1) z),bundle k z u) := by
  simp only [prepare,encode,purge_ok,batch_ok]
  cases u.2 <;> simp [close,restrict,share,J.blue.set]

def closeCode : Build K (fun z : Shared J × Option (Fin m) => close J z.1 z.2)
    (120+unitFee d h l) := by
  apply Build.limit
  · refine' (casesO (K := K) (p := fun z : Shared J × Option (Fin m) => z.2)
      (f := fun z => z.1)
      (g := fun z j => (z.1.1,z.1.2.1,J.blue.erase z.1.2.2.1 j,z.1.2.2.2)) _ _ _).equal _
    rotate_left 3
    · scalar
    · scalar
    · apply pair
      · scalar
      · apply pair
        · scalar
        · exact pair ((pair (atom .fst).proj₁.proj₂.proj₂.proj₁ (atom .snd)).seq J.blue.remove)
            (atom .fst).proj₁.proj₂.proj₂.proj₂
    · intro z; unfold close; cases z.2 <;> rfl
  · omega

def base (d h l k : ℕ) := 2000*(h+k+1)*(k+1)+unitFee d h l

def prepareCode (k : ℕ) : Build K (prepare J k) (base d h l k) := by
  apply Build.limit
  · exact pair ((pair (atom .fst).proj₁ (atom .snd).proj₂).seq (closeCode J))
      (pair ((pair (atom .snd).proj₂ (atom .fst).proj₂).seq (purgeCode J k (k+1)))
        ((pair (atom .snd) (atom .fst).proj₂).seq (batchCode J k)))
  · unfold base; ring_nf; omega

def operation (P : Inserter J k (k+1)) : Cmd K (ActionIn J k) (Set J k) :=
  .seq (prepareCode J k).program (.pair (.atom .fst) P.code)

def credit (d h l k : ℕ) (z : Queue K X d m k) :=
  stored k (k+1) z*levelFee d h l
def rate (d h l k : ℕ) := base d h l k+2+(k+1)*(k+1)*levelFee d h l

theorem operation_ok (P : Inserter J k (k+1)) (g : Cloud K d m) (v : Flags m)
    (z : Queue K X d m k) (u : Event K X d m) :
    Likely (fun w : Bits S l =>
      let out := (operation J P).run (encode J k g v z w,u)
      let z' := event g v k z u
      out.1 = encode J k g (restrict v u.2) z' w ∧
        out.2+credit d h l k z' ≤ rate d h l k+credit d h l k z) (danger m S) := by
  let y := flush u.2 k (k+1) z
  let a := bundle k z u
  apply (P.spec g (restrict v u.2) y a).map
  intro w hw
  obtain ⟨he,ht⟩ := (prepareCode J k).spec (encode J k g v z w,u)
  rw [prepare_eq] at he
  simp only [operation,Cmd.run,Atom.ticks,addCost,he]
  refine ⟨congrArg (fun p => (share J w g (restrict v u.2),p)) hw.1,?_⟩
  have hm := Nat.mul_le_mul_right (levelFee d h l) (amortized g (restrict v u.2) a y)
  rw [add_mul,add_mul] at hm
  have hc := hw.2
  have hy : stored k (k+1) y = stored k (k+1) z := (after_flush z u.2).2
  rw [hy] at hm
  unfold event rate credit
  unfold y a at hm hc
  omega

def lookup (k : ℕ) : Build K (fun z : Set J k => pick J k (k+1) z.2) (2+(200*k+2)) :=
  (atom .snd).seq (pickCode J k (k+1))

def spawn (k : ℕ) :
    Build K (fun x : Bits S l × Cloud K d m × Flags m =>
      encode J k x.2.1 x.2.2 (empty k (k+1)) x.1)
      (100+5*k+m*(2*unitFee d h l)) := by
  apply Build.limit
  · apply equal (f := fun x : Bits S l × Cloud K d m × Flags m =>
      (share J x.1 x.2.1 x.2.2,(empty k (k+1) : Packed J k (k+1))))
    · exact pair (pair (atom .fst) (pair (atom .snd).proj₁
        (pair J.blue.load ((atom .nzero).seq (blank J)))))
        ((atom .nzero).seq (emptyCode J k (k+1)))
    · intro x; rw [encode,pack_empty]
  · unfold unitFee; ring_nf; omega

end WLMI.Conga
end
