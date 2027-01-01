import WLMI.Distances.CongaBuild

/-!
# A binary counter of blocks

Index k counts the remaining levels, b is the current block capacity.
Each event inserts exactly one batch, padded by absent entries.
Erased targets can displace at most one point per occupied level.
-/
noncomputable section
namespace WLMI.Conga
open Function Near Delay LV
variable {K X : Type} [Field K] {m n b d k t l h S : ℕ}
variable {g : Cloud K d m} {v : Flags m} {a : Bag K X d b} {x : Red K X d}
  {t₀ t₁ : Book K X d m} {i j : Fin m} {P : Red K X d → Prop}

def append (a : Bag K X d b) (c : Bag K X d n) : Bag K X d (b+n) :=
  fun i => Sum.elim a c (finSumFinEquiv.symm i)

omit [Field K] in
theorem appears {c : Bag K X d n} :
    present (append a c) x ↔ present a x ∨ present c x := by
  constructor
  · rintro ⟨i,hi⟩
    obtain ⟨j,rfl⟩ := (finSumFinEquiv (m := b) (n := n)).surjective i
    simp only [append,Equiv.symm_apply_apply] at hi
    cases j with
    | inl i => exact .inl ⟨i,hi⟩
    | inr i => exact .inr ⟨i,hi⟩
  · rintro (⟨i,hi⟩|⟨i,hi⟩)
    · exact ⟨Fin.castAdd n i,by simp [append,hi]⟩
    · exact ⟨Fin.natAdd b i,by simp [append,hi]⟩

abbrev Slot (K X : Type) (d b : ℕ) (Y : Type) := Option (Bag K X d b × Y)

def Stack (K X : Type) (d : ℕ) (Y : Type) : ℕ → ℕ → Type
  | 0, _ => ℕ
  | k+1, b => Slot K X d b Y × Stack K X d Y k (b+b)

abbrev History (K X : Type) (d m k b : ℕ) := Stack K X d (Book K X d m) k b

variable {Y : Type}
def empty : (k b : ℕ) → Stack K X d Y k b
  | 0, _ => (0:ℕ)
  | k+1, b => (none,empty k (b+b))

def mass : (k b : ℕ) → History K X d m k b → ℕ
  | 0, _, _ => 0
  | k+1, b, (c,z) => (if c.isSome then 1 else 0) + 2*mass k (b+b) z

def stored : (k b : ℕ) → History K X d m k b → ℕ
  | 0, _, _ => 0
  | k+1, b, (c,z) => (if c.isSome then b*(k+1) else 0) + stored k (b+b) z

def flush (y : Option (Fin m)) : (k b : ℕ) →
    History K X d m k b → History K X d m k b
  | 0, _, z => z
  | k+1, b, (c,z) => (c.map (fun u => (u.1,erase u.2 y)),flush y k (b+b) z)

def recall (y : Option (Fin m)) : (k b : ℕ) →
    History K X d m k b → Bag K X d k
  | 0, _, _ => Fin.elim0
  | k+1, b, (c,z) =>
    append (recall y k (b+b) z) (fun _ : Fin 1 => c.bind (fun u => reissue u.2 y))

def add (g : Cloud K d m) (v : Flags m) : (k b : ℕ) →
    History K X d m k b → Bag K X d b → History K X d m k b
  | 0, _, z, _ => z
  | k+1, b, (c,z), a =>
    match c with
    | none => (some (a,write g v a),z)
    | some u => (none,add g v k (b+b) z (append a u.1))

def Sound (g : Cloud K d m) (v : Flags m) (P : Red K X d → Prop) :
    (k b : ℕ) → History K X d m k b → Prop
  | 0, _, _ => True
  | k+1, b, (c,z) =>
    (∀ u, c = some u → (∀ x, present u.1 x → P x) ∧ Strong g v u.1 u.2) ∧
      Sound g v P k (b+b) z

def Protects (g : Cloud K d m) (x : Red K X d) (j : Fin m) :
    (k b : ℕ) → History K X d m k b → Prop
  | 0, _, _ => False
  | k+1, b, (c,z) =>
    (∃ u, c = some u ∧ present u.1 x ∧ Covers g u.2 x j) ∨
      Protects g x j k (b+b) z

def Ready (g : Cloud K d m) (v : Flags m) (P : Red K X d → Prop)
    (k b : ℕ) (z : History K X d m k b) :=
  Sound g v P k b z ∧ ∀ x, P x → ∀ j, live g v x j → Protects g x j k b z

variable [DecidableEq K]

def best (A : Tour K X d m h) : (k b : ℕ) → History K X d m k b → Option (Hit K X d m)
  | 0, _, _ => none
  | k+1, b, (c,z) =>
    better (c.bind fun u => winner A u.2) (best A k (b+b) z)

end WLMI.Conga
end

/-! # Soundness and coverage of the live bins -/
noncomputable section
namespace WLMI.Conga
open Function Near Delay LV
variable {K X : Type} [Field K] {m n b d k t l h S : ℕ}
variable {g : Cloud K d m} {v : Flags m} {a : Bag K X d b} {x : Red K X d}
  {t₀ t₁ : Book K X d m} {i j : Fin m} {P : Red K X d → Prop}
variable {z : History K X d m k b} {y : Option (Fin m)}

theorem empty_ready (g : Cloud K d m) (v : Flags m) (k b : ℕ) :
    Ready (X := X) g v (fun _ => False) k b (empty k b) := by
  refine ⟨?_,by simp⟩
  induction k generalizing b with
  | zero => trivial
  | succ k ih => exact ⟨by simp,ih _⟩

theorem Sound.flush_all (hs : Sound g v P k b z) (y : Option (Fin m)) :
    Sound g (restrict v y) P k b (flush y k b z) := by
  induction k generalizing b with
  | zero => trivial
  | succ k ih =>
    rcases z with ⟨c,z⟩
    rw [Sound] at hs
    rw [flush,Sound]
    refine ⟨?_,ih hs.2⟩
    intro u hu
    obtain ⟨p,hp,rfl⟩ := Option.map_eq_some_iff.mp hu
    obtain ⟨ha,hb⟩ := hs.1 p hp
    exact ⟨ha,hb.remove y⟩

theorem Sound.recalled (hs : Sound g v P k b z) (hx : present (recall y k b z) x) :
    P x := by
  induction k generalizing b with
  | zero => obtain ⟨i,_⟩ := hx; exact Fin.elim0 i
  | succ k ih =>
    rcases z with ⟨c,z⟩
    rw [Sound] at hs
    rw [recall,appears] at hx
    rcases hx with h|⟨_,he⟩
    · exact ih hs.2 h
    · obtain ⟨u,hu,hx⟩ := Option.bind_eq_some_iff.mp he
      obtain ⟨ha,hb⟩ := hs.1 u hu
      exact ha _ (hb.reissue_mem hx)

theorem Protects.flush_all (hs : Protects g x j k b z) (hl : live g (restrict v y) x j) :
    present (recall y k b z) x ∨ Protects g x j k b (flush y k b z) := by
  induction k generalizing b with
  | zero => exact (show False from hs).elim
  | succ k ih =>
    rcases z with ⟨c,z⟩
    rw [Protects] at hs
    rw [recall,appears,flush,Protects]
    rcases hs with ⟨u,rfl,hs,hc⟩|hs
    · by_cases he : reissue u.2 y = some x
      · exact .inl (.inr ⟨0,he⟩)
      · exact .inr (.inl ⟨_,rfl,hs,hc.erase hl he⟩)
    · exact (ih hs).imp Or.inl Or.inr

theorem Sound.grow {P' : Red K X d → Prop} (hs : Sound g v P k b z)
    (hp : ∀ x, P x → P' x) : Sound g v P' k b z := by
  induction k generalizing b with
  | zero => trivial
  | succ k ih =>
    rcases z with ⟨c,z⟩
    rw [Sound] at hs ⊢
    exact ⟨fun u h => ⟨fun x hx => hp _ ((hs.1 u h).1 _ hx),(hs.1 u h).2⟩,ih hs.2⟩

theorem Sound.add_all (hs : Sound g v P k b z) (hx : ∀ x, present a x → P x) :
    Sound g v P k b (add g v k b z a) := by
  induction k generalizing b with
  | zero => trivial
  | succ k ih =>
    rcases z with ⟨c,z⟩
    rw [Sound] at hs
    cases c with
    | none =>
      rw [add,Sound]
      exact ⟨fun _ h => by cases h; exact ⟨hx,(write_ok ..).1⟩,hs.2⟩
    | some u =>
      rw [add,Sound]
      refine ⟨by simp,ih hs.2 ?_⟩
      exact fun x h => (appears.mp h).elim (hx x) ((hs.1 u rfl).1 x)

theorem protects_add (hl : live g v x j) (hk : mass k b z + 1 < 2^k)
    (hp : present a x ∨ Protects g x j k b z) :
    Protects g x j k b (add g v k b z a) := by
  induction k generalizing b with
  | zero => simp [mass] at hk
  | succ k ih =>
    rcases z with ⟨c,z⟩
    rw [Protects] at hp
    cases c with
    | none =>
      rw [add,Protects]
      rcases hp with h|(⟨_,he,_⟩|h)
      · exact .inl ⟨_,rfl,h,(write_ok ..).2 _ h j hl⟩
      · contradiction
      · exact .inr h
    | some u =>
      rw [add,Protects]
      simp only [mass,Option.isSome_some,ite_true,pow_succ] at hk
      refine .inr (ih (by omega) ?_)
      rw [appears]
      rcases hp with h|(⟨_,he,h,_⟩|h)
      · exact .inl (.inl h)
      · cases he; exact .inl (.inr h)
      · exact .inr h

variable [DecidableEq K] (A : Tour K X d m h)

theorem Sound.best_mem {u : Hit K X d m} (hs : Sound g v P k b z)
    (he : best A k b z = some u) : Valid g v P u := by
  induction k generalizing b with
  | zero => simp [best] at he
  | succ k ih =>
    rcases z with ⟨c,z⟩
    rw [Sound] at hs
    rw [best] at he
    rcases better_mem he with h|h
    · obtain ⟨p,hp,hp'⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨ha,hb⟩ := hs.1 p hp
      exact (winner_mem A hb hp').more ha
    · exact ih hs.2 h

theorem Protects.best_le (hs : Protects g x j k b z) :
    ∃ u, best A k b z = some u ∧ u.1 ≤ cost g x j := by
  induction k generalizing b with
  | zero => exact (show False from hs).elim
  | succ k ih =>
    rcases z with ⟨c,z⟩
    rw [Protects] at hs
    rw [best]
    rcases hs with ⟨u,rfl,_,hu⟩|hz
    · obtain ⟨v,hv,hl⟩ := winner_le A hu
      obtain ⟨w,hw,hw'⟩ := better_le (x := winner A u.2) (y := best A k (b+b) z) (.inl hv)
      exact ⟨w,hw,hw'.trans hl⟩
    · obtain ⟨v,hv,hl⟩ := ih hz
      obtain ⟨w,hw,hw'⟩ := better_le (x := c.bind (fun u => winner A u.2)) (.inr hv)
      exact ⟨w,hw,hw'.trans hl⟩

end WLMI.Conga
end

/-! # Exact counting of the widths visited by a carry chain -/
noncomputable section
namespace WLMI.Conga
open Function Near Delay LV
variable {K X : Type} [Field K] {m n b d k t l h S : ℕ}
variable {g : Cloud K d m} {v : Flags m} {a : Bag K X d b} {x : Red K X d}
  {t₀ t₁ : Book K X d m} {i j : Fin m} {P : Red K X d → Prop}
variable {z : History K X d m k b} {y : Option (Fin m)}

def visited : (k b : ℕ) → History K X d m k b → ℕ
  | 0, b, _ => b
  | k+1, b, (c,z) => b + (if c.isSome then visited k (b+b) z else 0)

omit [Field K] in
theorem empty_mass (k b : ℕ) :
    mass (m := m) (K := K) (X := X) (d := d) k b (empty k b) = 0 ∧
    stored (m := m) (K := K) (X := X) (d := d) k b (empty k b) = 0 := by
  induction k generalizing b with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih => simp [empty,mass,stored,(ih (b+b)).1,(ih (b+b)).2]

omit [Field K] in
theorem after_flush (z : History K X d m k b) (y : Option (Fin m)) :
    mass k b (flush y k b z) = mass k b z ∧ stored k b (flush y k b z) = stored k b z := by
  induction k generalizing b with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    rcases z with ⟨c,z⟩
    simp [flush,mass,stored,(ih z).1,(ih z).2]

theorem mass_add (g : Cloud K d m) (v : Flags m) (a : Bag K X d b)
    (hk : mass k b z + 1 < 2^k) : mass k b (add g v k b z a) = mass k b z + 1 := by
  induction k generalizing b with
  | zero => simp [mass] at hk
  | succ k ih =>
    rcases z with ⟨c,z⟩
    cases c with
    | none => simp [add,mass,Nat.add_comm]
    | some u =>
      simp only [mass,Option.isSome_some,ite_true,pow_succ] at hk
      simp only [add,mass,Option.isSome_none,Option.isSome_some,ite_true,ite_false,
        Bool.false_eq_true,ih (z := z) (append a u.1) (by omega)]
      omega

theorem amortized (g : Cloud K d m) (v : Flags m) (a : Bag K X d b)
    (z : History K X d m k b) :
    visited k b z + stored k b (add g v k b z a) ≤ b*(k+1) + stored k b z := by
  induction k generalizing b with
  | zero => simp [visited,stored]
  | succ k ih =>
    rcases z with ⟨c,z⟩
    cases c with
    | none => simp [add,visited,stored,Nat.mul_succ]; omega
    | some u =>
      have ht := ih (append a u.1) z
      simp [add,visited,stored]
      ring_nf at ht ⊢; omega

abbrev Queue (K X : Type) (d m k : ℕ) := History K X d m k (k+1)
abbrev Event (K X : Type) (d m : ℕ) := Option (Red K X d) × Option (Fin m)
def bundle (k : ℕ) (z : Queue K X d m k) (u : Event K X d m) : Bag K X d (k+1) :=
  append (recall u.2 k (k+1) z) (fun _ : Fin 1 => u.1)

omit [Field K] in
theorem bundle_mem {k : ℕ} {z : Queue K X d m k} {u : Event K X d m} :
    present (bundle k z u) x ↔ present (recall u.2 k (k+1) z) x ∨ u.1 = some x := by
  unfold bundle; rw [appears]; simp [present]

def event (g : Cloud K d m) (v : Flags m) (k : ℕ) (z : Queue K X d m k) (u : Event K X d m) :=
  add g (restrict v u.2) k (k+1) (flush u.2 k (k+1) z) (bundle k z u)

def includes (P : Red K X d → Prop) (p : Option (Red K X d)) (x : Red K X d) :=
  P x ∨ p = some x

theorem event_ok {k : ℕ} {z : Queue K X d m k} (u : Event K X d m)
    (hz : Ready g v P k (k+1) z) (hk : mass k (k+1) z+1 < 2^k) :
    Ready g (restrict v u.2) (includes P u.1) k (k+1) (event g v k z u) ∧
    mass k (k+1) (event g v k z u) = mass k (k+1) z + 1 := by
  have ht := (after_flush z u.2).1
  have hs : mass k (k+1) (flush u.2 k (k+1) z) + 1 < 2^k := by omega
  refine ⟨⟨?_,?_⟩,(mass_add g _ _ hs).trans (by rw [ht])⟩
  · apply ((hz.1.flush_all u.2).grow (P' := includes P u.1) (fun _ h => Or.inl h)).add_all
    intro x hx
    exact (bundle_mem.mp hx).imp (fun h => hz.1.recalled h) id
  · intro x hx j hj
    apply protects_add hj hs
    rcases hx with hx|hx
    · exact ((hz.2 _ hx _ (live_restrict hj)).flush_all hj).imp
        (fun h => bundle_mem.mpr (.inl h)) id
    · exact .inl (bundle_mem.mpr (.inr hx))

end WLMI.Conga
end

/-! # Handle representation of the hierarchy -/
noncomputable section
namespace WLMI.Conga
open Function Near Delay LV
variable {K X : Type} [Field K] {m n b d k t l h S : ℕ}
variable {g : Cloud K d m} {v : Flags m} {a : Bag K X d b} {x : Red K X d}
  {t₀ t₁ : Book K X d m} {i j : Fin m} {P : Red K X d → Prop}
open Model Model.Build
variable [DecidableEq K]
variable (J : Device K X d m S h l)

abbrev Bucket (b : ℕ) := Slot K X d b (Table J)
abbrev Packed (k b : ℕ) := Stack K X d (Table J) k b

def pack : (k b : ℕ) → History K X d m k b → Packed J k b
  | 0, _, z => z
  | k+1, b, (c,z) => (c.map (fun u => (u.1,rep J u.2)),pack k (b+b) z)

def clean (y : Option (Fin m)) (c : Bucket J b) : Bucket J b :=
  c.map (fun u => (u.1,putCell J y u.2))

def recovery (y : Option (Fin m)) (c : Bucket J b) :=
  c.bind (fun u => register J y u.2)

def top (c : Bucket J b) := c.bind (fun u => J.T.win u.2.2)

def purge (y : Option (Fin m)) : (k b : ℕ) → Packed J k b → Packed J k b
  | 0, _, z => z
  | k+1, b, (c,z) => (clean J y c,purge y k (b+b) z)

def rescue (y : Option (Fin m)) : (k b : ℕ) → Packed J k b → Bag K X d k
  | 0, _, _ => Fin.elim0
  | k+1, b, (c,z) =>
    append (rescue y k (b+b) z) (fun _ : Fin 1 => recovery J y c)

def pick : (k b : ℕ) → Packed J k b → Option (Hit K X d m)
  | 0, _, _ => none
  | k+1, b, (c,z) => better (top J c) (pick k (b+b) z)

theorem pack_empty (k b : ℕ) : pack J k b (empty k b) = empty k b := by
  induction k generalizing b with
  | zero => rfl
  | succ k ih => simp [empty,pack,ih]; rfl

theorem purge_ok (y : Option (Fin m)) (z : History K X d m k b) :
    purge J y k b (pack J k b z) = pack J k b (flush y k b z) := by
  induction k generalizing b with
  | zero => rfl
  | succ k ih =>
    rcases z with ⟨c,z⟩
    cases c <;> simp only [purge,pack,flush,clean,Option.map_none,Option.map_some,putCell_rep,ih] <;> rfl

theorem rescue_ok (y : Option (Fin m)) (z : History K X d m k b) :
    rescue J y k b (pack J k b z) = recall y k b z := by
  induction k generalizing b with
  | zero => rfl
  | succ k ih =>
    rcases z with ⟨c,z⟩
    cases c <;> simp [rescue,pack,recall,recovery,register_rep,ih]

theorem pick_ok (z : History K X d m k b) : pick J k b (pack J k b z) = best J.T k b z := by
  induction k generalizing b with
  | zero => rfl
  | succ k ih =>
    rcases z with ⟨c,z⟩
    cases c <;> simp [pick,pack,best,top,rep,winner,ih]

def appendCode : Build K (fun z : Bag K X d b × Bag K X d n => append z.1 z.2)
    (1+(b+n)*40) := by
  apply Build.limit
  · apply table
    refine' (casesS (K := K)
      (p := fun z : (Bag K X d b × Bag K X d n) × Fin (b+n) =>
        (finSumFinEquiv (m := b) (n := n)).symm z.2)
      (f := fun z i => z.1.1 i) (g := fun z i => z.1.2 i) _ _ _).equal _
    rotate_left 3
    · apply Reduce.sepCode; scalar
    · scalar
    · scalar
    · intro z; unfold append
      cases (finSumFinEquiv (m := b) (n := n)).symm z.2 <;> rfl
  · norm_num; omega

abbrev CIn (b : ℕ) := Option (Fin m) × Bucket J b

def cleanCode : Build K (fun z : CIn J b => clean J z.1 z.2) (550*(h+1)) := by
  apply Build.limit
  · unfold clean
    apply mapO (g := fun (z : CIn J b) (u : Bag K X d b × Table J) => (u.1,putCell J z.1 u.2))
    · scalar
    · exact pair (atom .snd).proj₁ ((pair (atom .fst).proj₁ (atom .snd).proj₂).seq
        (putCellCode J))
  · omega

def recoveryCode : Build K (fun z : CIn J b => recovery J z.1 z.2) (350*(h+1)) := by
  apply Build.limit
  · exact bindO (f := fun (z : CIn J b) (u : Bag K X d b × Table J) => register J z.1 u.2) (atom .snd)
      ((pair (atom .fst).proj₁ (atom .snd).proj₂).seq (registerCode J))
  · omega

def topCode : Build K (fun z : Bucket J b => top J z) 30 := by
  apply Build.limit
  · exact bindO (f := fun _ (u : Bag K X d b × Table J) => J.T.win u.2.2) (atom .copy)
      ((atom .snd).proj₂.proj₂.seq J.T.best)
  · omega

end WLMI.Conga
end

/-! # Static code for a logarithmic hierarchy of differently sized blocks -/
noncomputable section
namespace WLMI.Conga
open Function Near Delay LV
variable {K X : Type} [Field K] {m n b d k t l h S : ℕ}
variable {g : Cloud K d m} {v : Flags m} {a : Bag K X d b} {x : Red K X d}
  {t₀ t₁ : Book K X d m} {i j : Fin m} {P : Red K X d → Prop}
open Model Model.Build
variable [DecidableEq K]
variable (J : Device K X d m S h l)

def emptyCode (k b : ℕ) : Build K (fun _ : ℕ => (empty k b : Packed J k b)) (4*k+2) := by
  induction k generalizing b with
  | zero => exact atom .nzero
  | succ k ih => exact (pair (atom .nil) (ih (b+b))).limit (by omega)

def pickCode (k b : ℕ) : Build K (pick J k b) (200*k+2) := by
  induction k generalizing b with
  | zero => exact atom .nil
  | succ k ih =>
    apply Build.limit
    · exact (pair ((atom .fst).seq (topCode (b := b) J))
        ((atom .snd).seq (ih (b+b)))).seq bestOfTwo
    · omega

abbrev WipeIn (k b : ℕ) := Option (Fin m) × Packed J k b

def purgeCode (k b : ℕ) :
    Build K (fun z : WipeIn J k b => purge J z.1 k b z.2) (600*(h+1)*k+2) := by
  induction k generalizing b with
  | zero => exact (atom .snd).limit (by omega)
  | succ k ih =>
    apply Build.limit
    · exact pair ((pair (atom .fst) (atom .snd).proj₁).seq (cleanCode (b := b) J))
        ((pair (atom .fst) (atom .snd).proj₂).seq (ih (b+b)))
    · ring_nf; omega

def sendCode (k b : ℕ) :
    Build K (fun z : WipeIn J k b => rescue J z.1 k b z.2) (500*(h+k+1)*k+20) := by
  induction k generalizing b with
  | zero =>
    apply Build.limit
    · apply equal (f := fun _ : WipeIn J 0 b => fun _ : Fin 0 => (none : Option (Red K X d)))
      · exact table (atom .nil)
      · intro z; funext i; exact Fin.elim0 i
    · omega
  | succ k ih =>
    apply Build.limit
    · exact (pair ((pair (atom .fst) (atom .snd).proj₂).seq (ih (b+b)))
          (table (n := 1) ((pair (atom .fst).proj₁ (atom .fst).proj₂.proj₁).seq
            (recoveryCode (b := b) J)))).seq appendCode
    · ring_nf; omega

abbrev BatchIn (k : ℕ) := Event K X d m × Packed J k (k+1)

def batched (k : ℕ) (u : Event K X d m) (s : Packed J k (k+1)) :=
  append (rescue J u.2 k (k+1) s) (fun _ : Fin 1 => u.1)

theorem batch_ok (k : ℕ) (u : Event K X d m) (z : Queue K X d m k) :
    batched J k u (pack J k (k+1) z) = bundle k z u := by
  simp only [batched,bundle,rescue_ok]

def batchCode (k : ℕ) :
    Build K (fun z : BatchIn J k => batched J k z.1 z.2) (600*(h+k+1)*(k+1)) := by
  apply Build.limit
  · exact (pair ((pair (atom .fst).proj₂ (atom .snd)).seq (sendCode J k (k+1)))
      (table (n := 1) (atom .fst).proj₁.proj₁)).seq appendCode
  · ring_nf; omega

end WLMI.Conga
end
