import WLMI.Distances.CongaCover
import WLMI.Arrays.Buffer

/-! # Keeping the best pair after a blue deletion -/
noncomputable section
namespace WLMI.Conga
open Function Near Delay LV
variable {K X : Type} [Field K] {m n b d k t l h S : ℕ}
variable {g : Cloud K d m} {v : Flags m} {a : Bag K X d b} {x : Red K X d}
  {t₀ t₁ : Book K X d m} {i j : Fin m} {P : Red K X d → Prop}

def predOf (t : Book K X d m) (j : Fin m) := (t j).map Prod.fst
def wins (t : Book K X d m) (j : Fin m) := (t j).map Prod.snd
def remove (t : Book K X d m) (j : Fin m) := update t j none

def restrict (v : Flags m) : Option (Fin m) → Flags m
  | none => v
  | some j => drop v j

def reissue (t : Book K X d m) (y : Option (Fin m)) := y.bind (predOf t)

def erase (t : Book K X d m) : Option (Fin m) → Book K X d m
  | none => t
  | some j => remove t j

variable {y : Option (Fin m)} {U : Red K X d → Prop}

theorem live_drop : live g (drop v i) x j ↔ j ≠ i ∧ live g v x j := by
  by_cases he : j = i <;> simp [live,nextTo,drop,he]

theorem live_restrict (hj : live g (restrict v y) x j) : live g v x j := by
  cases y
  · exact hj
  · exact (live_drop.mp hj).2

theorem Strong.remove (hs : Strong g v a t₀) (y : Option (Fin m)) :
    Strong g (restrict v y) a (erase t₀ y) := by
  cases y with
  | none => exact hs
  | some i =>
    intro k p u he
    have hne : k ≠ i := by rintro rfl; simp [erase,Conga.remove] at he
    obtain ⟨hp,⟨hx,hl,hc⟩,hj,hm⟩ := hs k p u (by simpa [erase,Conga.remove,hne] using he)
    exact ⟨hp,⟨hx,live_drop.mpr ⟨hj ▸ hne,hl⟩,hc⟩,hj,
      fun x h hx => hm x h (live_drop.mp hx).2⟩

theorem Strong.reissue_mem (hs : Strong g v a t₀) (he : reissue t₀ y = some x) :
    present a x := by
  obtain ⟨i,_,hi⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨⟨p,u⟩,hp,h⟩ := Option.map_eq_some_iff.mp hi
  subst x
  exact (hs i p u hp).1

theorem Covers.erase (hc : Covers g t₀ x j) (hj : live g (restrict v y) x j)
    (hne : reissue t₀ y ≠ some x) : Covers g (Conga.erase t₀ y) x j := by
  cases y with
  | none => exact hc
  | some i =>
    obtain ⟨k,p,u,ht,hz,hl⟩ := hc
    have hn : k ≠ i := by
      rintro rfl
      rcases hz with rfl|rfl
      · exact (live_drop.mp hj).1 rfl
      · exact hne (by simp [reissue,predOf,ht])
    exact ⟨k,p,u,by simp [Conga.erase,remove,hn,ht],hz,hl⟩

abbrev Tour (K X : Type) [Field K] [DecidableEq K] (d m h : ℕ) :=
  Fast.TreeCost K (Red K X d × Fin m) m (200*(h+1)*m) (200*(h+1))

variable [DecidableEq K] (A : Tour K X d m h)

def winner (t : Book K X d m) := A.win (A.load (wins t))

omit [DecidableEq K] in
theorem Valid.more {z : Hit K X d m} (he : Valid g v U z) (hP : ∀ x, U x → P x) :
    Valid g v P z := ⟨hP _ he.1,he.2⟩

theorem winner_mem {z : Hit K X d m} (hs : Strong g v a t₀)
    (he : winner A t₀ = some z) : Valid g v (present a) z := by
  obtain ⟨j,hj⟩ := A.member he
  obtain ⟨⟨p,u⟩,hp,rfl⟩ := Option.map_eq_some_iff.mp hj
  exact (hs _ _ _ hp).2.1

theorem winner_le (hc : Covers g t₀ x j) :
    ∃ z, winner A t₀ = some z ∧ z.1 ≤ cost g x j := by
  obtain ⟨k,p,u,hk,_,hu⟩ := hc
  obtain ⟨z,hz,hl⟩ := A.lower (v := wins t₀) (i := k) (z := u) (by simp [wins,hk])
  exact ⟨z,hz,hl.trans hu⟩

end WLMI.Conga
end

/-! # A shared empty table, point updates, and a tournament over the active cells -/
noncomputable section
namespace WLMI.Conga
open Function Near Delay LV
variable {K X : Type} [Field K] {m n b d k t l h S : ℕ}
variable {g : Cloud K d m} {v : Flags m} {a : Bag K X d b} {x : Red K X d}
  {t₀ t₁ : Book K X d m} {i j : Fin m} {P : Red K X d → Prop}
open Model Model.Build
variable [DecidableEq K]

abbrev Index (K X : Type) [Field K] [DecidableEq K] (d m h : ℕ) :=
  Buffer.Store K (Cell K X d m) m (100*(h+1)*m) (100*(h+1))

structure Device (K X : Type) [Field K] [DecidableEq K] (d m S h l : ℕ) where
  blue : Near.Oracle K d m S h l
  A : Index K X d m h
  T : Tour K X d m h

def device (hm : 0 < m) (hs : m ≤ S) (hh : m ≤ 2^h) : Device K X d m S h l :=
  ⟨oracle hm hs hh,Buffer.balanced h hm hh,Fast.selector h hm hh⟩

variable (J : Device K X d m S h l)

abbrev Table := J.A.Data × J.T.Data

def rep (t : Book K X d m) : Table J := (J.A.load t,J.T.load (wins t))

def set (z : Table J) (j : Fin m) (c : Cell K X d m) : Table J :=
  (J.A.set z.1 j c,J.T.alter z.2 j (c.map Prod.snd))

def disp (z : Table J) (j : Fin m) := (J.A.get z.1 j).map Prod.fst

theorem set_rep (t : Book K X d m) (j : Fin m) (c : Cell K X d m) :
    set J (rep J t) j c = rep J (update t j c) := by
  simp only [rep,set,J.A.write,J.T.set]
  have hh : update (wins t) j (c.map Prod.snd) = wins (update t j c) := by
    funext i
    by_cases hi : i = j <;> simp [hi,wins]
  rw [hh]

theorem disp_rep (t : Book K X d m) (j : Fin m) :
    disp J (rep J t) j = predOf t j := by
  simp only [disp,rep,J.A.read,predOf]

def blank : Build K (fun _ : ℕ => rep J (fun _ => none)) (10+400*(h+1)*m) := by
  apply Build.limit
  · exact pair ((table (atom .nil)).seq J.A.make) ((table (atom .nil)).seq J.T.make)
  · ring_nf; omega

def setCode : Build K (fun z : Table J × Fin m × Cell K X d m => set J z.1 z.2.1 z.2.2)
    (400*(h+1)) := by
  apply Build.limit
  · unfold set
    apply pair
    · exact (pair (atom .fst).proj₁ (atom .snd)).seq J.A.change
    · exact (pair (atom .fst).proj₂ (pair (atom .snd).proj₁
        (mapO (g := fun _ (t : Red K X d × Hit K X d m) => t.2) (atom .snd).proj₂ (atom .snd).proj₂))).seq J.T.change
  · omega

def dispCode : Build K (fun z : Table J × Fin m => disp J z.1 z.2)
    (200*(h+1)) := by
  apply Build.limit
  · exact mapO (g := fun _ t => t.1) ((pair (atom .fst).proj₁ (atom .snd)).seq J.A.peek)
      (atom .snd).proj₁
  · omega

def putCell (y : Option (Fin m)) (z : Table J) : Table J :=
  match y with
  | none => z
  | Option.some j => set J z j none

def register (y : Option (Fin m)) (z : Table J) := y.bind (disp J z)

theorem putCell_rep (t : Book K X d m) (y : Option (Fin m)) :
    putCell J y (rep J t) = rep J (erase t y) := by
  cases y
  · rfl
  · exact set_rep ..

theorem register_rep (t : Book K X d m) (y : Option (Fin m)) :
    register J y (rep J t) = reissue t y := by
  cases y
  · rfl
  · exact disp_rep ..

abbrev Wipe := Option (Fin m) × Table J

def putCellCode : Build K (fun z : Wipe J => putCell J z.1 z.2)
    (500*(h+1)) := by
  apply Build.limit
  · refine' (casesO (K := K) (p := fun z : Wipe J => z.1)
      (f := fun z => z.2) (g := fun z i => set J z.2 i none) _ _ _).equal _
    rotate_left 3
    · scalar
    · scalar
    · exact (pair (atom .fst).proj₂ (pair (atom .snd) (atom .nil))).seq (setCode J)
    · intro z; unfold putCell; cases z.1 <;> rfl
  · omega

def registerCode : Build K (fun z : Wipe J => register J z.1 z.2)
    (300*(h+1)) := by
  apply Build.limit
  · refine' (casesO (K := K) (p := fun z : Wipe J => z.1)
      (f := fun _ => none) (g := fun z i => disp J z.2 i) _ _ _).equal _
    rotate_left 3
    · scalar
    · scalar
    · exact (pair (atom .fst).proj₂ (atom .snd)).seq (dispCode J)
    · intro z; unfold register; cases z.1 <;> rfl
  · omega

end WLMI.Conga
end

/-!
# Constructing a line by two queries per registration

The blue tree used here is a local version of the tree of live targets.
The caller retains its original root.
-/
noncomputable section
namespace WLMI.Conga
open Function Near Delay LV
variable {K X : Type} [Field K] {m n b d k t l h S : ℕ}
variable {g : Cloud K d m} {v : Flags m} {a : Bag K X d b} {x : Red K X d}
  {t₀ t₁ : Book K X d m} {i j : Fin m} {P : Red K X d → Prop}
open Model Model.Build
variable [DecidableEq K]
variable (J : Device K X d m S h l) (R : Oracle K d b S h l)

abbrev Temp := J.blue.Data × Table J
abbrev Static := Cloud K d m × Bag K X d b × R.Data

def temp (w : Bits S l) (g : Cloud K d m) (v : Flags m) (t : Book K X d m) : Temp J :=
  (J.blue.encode w g (free v t),rep J t)
def stat (w : Bits S l) (g : Cloud K d m) (a : Bag K X d b) : Static R (X := X) (m := m) :=
  (g,a,R.encode w (sites a) (openSet b))

def prefer (z : Static (X := X) (m := m) R) (x : Red K X d) (j : Fin m) :=
  ((R.query z.2.2 (z.1 j).2).bind z.2.1).getD x

def putAt (g : Cloud K d m) (s : Temp J) (x : Red K X d) (j : Fin m) (y : Red K X d) :
    Temp J :=
  (J.blue.erase s.1 j,set J s.2 j (Option.some (x,cost g y j,y,j)))

def takeBlue (z : Static (X := X) (m := m) R) (s : Temp J) (x : Red K X d) : Temp J :=
  match J.blue.query s.1 x.1.2 with
  | none => s
  | Option.some j => putAt J z.1 s x j (prefer R z x j)

def takeRed (z : Static (X := X) (m := m) R) (i : Fin b) (s : Temp J) :=
  match z.2.1 i with
  | none => s
  | Option.some x => takeBlue J R z s x

theorem putAt_ok (w : Bits S l) (g : Cloud K d m) (v : Flags m) (t : Book K X d m)
    (x : Red K X d) (j : Fin m) (y : Red K X d) :
    putAt J g (temp J w g v t) x j y = temp J w g v (fill t g x j y) := by
  simp only [putAt,temp,J.blue.set,set_rep,free_fill]; rfl

theorem blue_ok (g : Cloud K d m) (v : Flags m) (t : Book K X d m)
    (a : Bag K X d b) (x : Red K X d) :
    Likely (fun w : Bits S l =>
      takeBlue J R (stat R w g a) (temp J w g v t) x = temp J w g v (assign g v a t x))
        (2*m+2*b) := by
  have hh := J.blue.exact g (free v t) x.1.2
  cases he : nearest g (free v t) x.1.2 with
  | none =>
    apply (hh.loosen (by omega)).map
    intro w hw
    unfold takeBlue assign
    have h₁ : J.blue.query (temp J w g v t).1 x.1.2 = none := hw.trans he
    rw [h₁,he]
  | some j =>
    apply (hh.and (R.exact (sites a) (openSet b) (g j).2)).map
    rintro w ⟨hw,hr⟩
    unfold takeBlue assign
    have h₁ : J.blue.query (temp J w g v t).1 x.1.2 = Option.some j := hw.trans he
    rw [h₁,he]
    simp only [prefer,stat,hr,incoming]; exact putAt_ok ..

theorem red_ok (g : Cloud K d m) (v : Flags m) (t : Book K X d m)
    (a : Bag K X d b) (i : Fin b) :
    Likely (fun w : Bits S l =>
      takeRed J R (stat R w g a) i (temp J w g v t) = temp J w g v (put g v a i t))
        (2*m+2*b) := by
  cases he : a i with
  | none =>
    apply certain
    intro w
    simp [takeRed,stat,he,put]
  | some x =>
    apply (blue_ok J R g v t a x).map
    intro w hw
    simpa only [stat,he,put,takeRed] using hw

def construct (z : Static (X := X) (m := m) R) (s : Temp J) : Table J :=
  ((List.finRange b).foldr (takeRed J R z) s).2

theorem construct_ok (g : Cloud K d m) (v : Flags m) (a : Bag K X d b) :
    Likely (fun w : Bits S l => construct J R (stat R w g a)
      (J.blue.encode w g v,rep J (fun _ => none)) = rep J (write g v a)) (b*(2*m+2*b)) := by
  have aux (s : List (Fin b)) :
      Likely (fun w => s.foldr (takeRed J R (stat R w g a))
        (J.blue.encode w g v,rep J (fun _ => none)) =
        temp J w g v (s.foldr (put g v a) (fun _ => none))) (s.length*(2*m+2*b)) := by
    induction s with
    | nil => apply certain; intro; rfl
    | cons i s ih =>
      rw [List.length_cons,Nat.succ_mul]
      apply (ih.and (red_ok J R g v (s.foldr (put g v a) (fun _ => none)) a i)).map
      rintro w ⟨ha,hb⟩
      rw [List.foldr_cons,ha]; exact hb
  have hh := aux (List.finRange b)
  rw [List.length_finRange] at hh
  exact hh.map (fun w hw => congrArg Prod.snd hw)

end WLMI.Conga
end

/-! # Charged code for the two searches and the local deletions -/
noncomputable section
namespace WLMI.Conga
open Function Near Delay LV
variable {K X : Type} [Field K] {m n b d k t l h S : ℕ}
variable {g : Cloud K d m} {v : Flags m} {a : Bag K X d b} {x : Red K X d}
  {t₀ t₁ : Book K X d m} {i j : Fin m} {P : Red K X d → Prop}
open Model Model.Build
variable [DecidableEq K]
variable (J : Device K X d m S h l) (R : Oracle K d b S h l)

def sitesCode : Build K (@sites K X _ b d) (1+b*(100+10*d)) := by
  apply Build.limit
  · unfold sites; apply table; apply getD
    · apply mapO (g := fun _ => Prod.fst) <;> scalar
    · apply pair
      · exact key0
      · apply table; exact atom .kzero
  · apply Nat.add_le_add_left; apply Nat.mul_le_mul_left; omega

def bindO {U Y Z : Type} {o : U → Option Y} {f : U → Y → Option Z}
    (pc : Build K o k) (qc : Build K (fun z : U × Y => f z.1 z.2) t) :
    Build K (fun z => (o z).bind (f z)) (k+2+max 2 t) :=
  (casesO (g := f) pc (atom .nil) qc).equal fun z => by cases o z <;> rfl

abbrev Pref := Static (X := X) (m := m) R × Red K X d × Fin m

def prefCode : Build K (fun z : Pref (X := X) (m := m) R =>
    prefer R z.1 z.2.1 z.2.2) (100+unitFee d h l) := by
  apply Build.limit
  · unfold prefer
    apply getD
    · apply bindO (f := fun (z : Pref (X := X) (m := m) R) => z.1.2.1)
      · apply Build.seq (q := R.ask)
          (f := fun z : Pref (X := X) (m := m) R => (z.1.2.2,(z.1.1 z.2.2).2)); scalar
      · scalar
    · scalar
  · omega

abbrev Take := Static (X := X) (m := m) R × Temp J × Red K X d
abbrev Put := Cloud K d m × Temp J × Red K X d × Fin m × Red K X d

def atCode : Build K (fun z : Put J =>
    putAt J z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)
    (400+unitFee d h l+400*(h+1)) := by
  apply Build.limit
  · unfold putAt cost
    apply pair
    · exact (pair (atom .snd).proj₁.proj₁ (atom .snd).proj₂.proj₂.proj₁).seq J.blue.remove
    · apply Build.seq (q := setCode J) (f := fun z : Put J =>
        (z.2.1.2,z.2.2.2.1,Option.some (z.2.2.1,z.2.2.2.2.1.1+(z.1 z.2.2.2.1).1,
          z.2.2.2.2,z.2.2.2.1)))
      scalar
  · omega

def takeBlueCode : Build K (fun z : Take J R =>
    takeBlue J R z.1 z.2.1 z.2.2) (900+3*unitFee d h l+400*(h+1)) := by
  apply Build.limit
  · refine' (casesO (K := K) (p := fun z : Take J R => J.blue.query z.2.1.1 z.2.2.1.2)
      (f := fun z => z.2.1)
      (g := fun z j => putAt J z.1.1 z.2.1 z.2.2 j (prefer R z.1 z.2.2 j)) _ _ _).equal _
    rotate_left 3
    · exact (pair (atom .snd).proj₁.proj₁ (atom .snd).proj₂.proj₁.proj₂).seq J.blue.ask
    · scalar
    · apply Build.seq (q := atCode J)
        (f := fun z : Take J R × Fin m =>
          (z.1.1.1,z.1.2.1,z.1.2.2,z.2,prefer R z.1.1 z.1.2.2 z.2))
      apply pair
      · scalar
      · apply pair
        · scalar
        · apply pair
          · scalar
          · apply pair
            · scalar
            · exact (pair (atom .fst).proj₁ (pair (atom .fst).proj₂.proj₂
                (atom .snd))).seq (prefCode R)
    · intro z; unfold takeBlue; cases J.blue.query z.2.1.1 z.2.2.1.2 <;> rfl
  · ring_nf; omega

abbrev Step := Static (X := X) (m := m) R × Fin b × Temp J

def takeRedCode : Build K (fun z : Step J R =>
    takeRed J R z.1 z.2.1 z.2.2) (5*unitFee d h l) := by
  apply Build.limit
  · refine' (casesO (K := K) (p := fun z : Step J R => z.1.2.1 z.2.1)
      (f := fun z => z.2.2) (g := fun z x => takeBlue J R z.1 z.2.2 x) _ _ _).equal _
    rotate_left 3
    · scalar
    · scalar
    · exact (pair (atom .fst).proj₁ (pair (atom .fst).proj₂.proj₂ (atom .snd))).seq
        (takeBlueCode J R)
    · intro z; unfold takeRed; cases z.1.2.1 z.2.1 <;> rfl
  · rw [max_eq_right (by omega)]
    unfold unitFee; ring_nf; omega

abbrev Both := Static (X := X) (m := m) R × Temp J

def constructCode : Build K (fun z : Both J R =>
    construct J R z.1 z.2) (5+b*(50+5*unitFee d h l)) := by
  apply Build.limit
  · unfold construct
    apply proj₂
    apply Build.fold (g := fun z : Both J R => takeRed J R z.1)
    · exact atom .snd
    · exact (pair (atom .fst).proj₁ (atom .snd)).seq (takeRedCode J R)
  · ring_nf; omega

end WLMI.Conga
end

/-! # The setup of a block costs only its own length times the query bound -/
noncomputable section
namespace WLMI.Conga
open Function Near Delay LV
variable {K X : Type} [Field K] {m n b d k t l h S : ℕ}
variable {g : Cloud K d m} {v : Flags m} {a : Bag K X d b} {x : Red K X d}
  {t₀ t₁ : Book K X d m} {i j : Fin m} {P : Red K X d → Prop}
open Model Model.Build
variable [DecidableEq K]
variable (J : Device K X d m S h l) (R : Oracle K d b S h l)

abbrev Shared := Bits S l × Cloud K d m × J.blue.Data × Table J

def share (w : Bits S l) (g : Cloud K d m) (v : Flags m) : Shared J :=
  (w,g,J.blue.encode w g v,rep J (fun _ => none))

def make (e : Shared J) (a : Bag K X d b) : Table J :=
  construct J R (stat R e.1 e.2.1 a) e.2.2

theorem make_ok (g : Cloud K d m) (v : Flags m) (a : Bag K X d b) :
    Likely (fun w : Bits S l => make J R (share J w g v) a = rep J (write g v a))
      (b*(2*m+2*b)) :=
  construct_ok J R g v a

abbrev MakeIn := Shared J × Bag K X d b

def loadRed : Build K (fun z : Bits S l × Bag K X d b =>
    R.encode z.1 (sites z.2) (openSet b)) (20+b*(130+10*d+unitFee d h l)) := by
  apply Build.limit
  · apply Build.seq (q := R.load)
      (f := fun z : Bits S l × Bag K X d b => (z.1,sites z.2,openSet b))
    exact pair (atom .fst) (pair ((atom .snd).seq sitesCode) (table (atom .yes)))
  · ring_nf; omega

def makeCode (hb : 0 < b) :
    Build K (fun z : MakeIn J (b := b) => make J R z.1 z.2) (b*(10*unitFee d h l)) := by
  apply Build.limit
  · unfold make stat
    apply Build.seq (q := constructCode J R)
      (f := fun z : MakeIn J (b := b) =>
        ((z.1.2.1,z.2,R.encode z.1.1 (sites z.2) (openSet b)),z.1.2.2))
    exact pair (pair (atom .fst).proj₂.proj₁ (pair (atom .snd)
      ((pair (atom .fst).proj₁ (atom .snd)).seq (loadRed R)))) (atom .fst).proj₂.proj₂
  · unfold unitFee
    ring_nf; omega

end WLMI.Conga
end
