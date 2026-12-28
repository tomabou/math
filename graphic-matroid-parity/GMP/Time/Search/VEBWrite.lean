import GMP.Time.Search.VEBUpdate

/-!
# Correctness and a worst-case cost bound for each insertion
-/

namespace GMP.Search.VEB

open GMP.Cost GMP.Queries.Digit

structure Fits (s : Sparse) (p h : ℕ) : Prop where
  pos : 0 < p
  size : p + space h ≤ s.size

structure Gives (a : Array ℕ) (s : Sparse) (p h : ℕ) (S : Set ℕ) (z : Run Register) : Prop where
  powers : z.1.1 = a
  size : z.1.2.size = s.size
  valid : Tree z.1.2.value p h S
  unchanged : Apart s.value z.1.2.value p h
  price : z.2 ≤ 143+369*h

variable {a : Array ℕ} {s t : Sparse} {p h i x : ℕ} {S : Set ℕ}

theorem Fits.head (f : Fits s p h) : p+1 < s.size := by
  have := room h
  have := f.size
  omega

theorem Fits.hold (f : Fits s p h) (eq : t.size = s.size) : Fits t p h :=
  ⟨f.pos,eq.symm ▸ f.size⟩

theorem Fits.lower (f : Fits s p (h+1)) (hi : i ≤ radix h) :
    Fits s (sector p (radix h) i) h :=
  ⟨(show 0 < p+2 by omega).trans_le (VEB.lower ..),(sector_bound p hi).trans f.size⟩

theorem work_spec (pw : Powers a h) (f : Fits s p h) (v : Tree s.value p h S)
    (hx : x < radix h) :
    Gives a s p h (insert x S) (work h ((a,s),h,p,x)) := by
  induction h generalizing s p S x with
  | zero =>
    obtain ⟨size,w,_⟩ := rise_spec s p x f.head
    rw [work_zero a f.pos.ne' f.head]
    exact ⟨rfl,size,v.still hx w (.inl rfl),w.apart _,le_rfl⟩
  | succ h ih =>
    obtain ⟨size,w,_⟩ := rise_spec s p x f.head
    have root := f.hold size
    have newRoot := w.apart (h+1)
    rw [work_next]
    by_cases stop : s.value p = 0 ∨ s.value p = x+1
    · simp only [stop_eq a h f.pos.ne' f.head stop,work_finished]
      exact ⟨rfl,size,v.still hx w (.inr stop),newRoot,
        show 177+2+(4+4*h) ≤ 143+369*(h+1) by omega⟩
    obtain ⟨nz,ne⟩ := not_or.mp stop
    obtain ⟨_,family,lt,_⟩ := v.toCluster hx w nz ne
    have which := hi_lt lt
    have room := root.lower which
    have sub := family.parts _ which
    let b := (rise (s,p,x)).1
    let y := forwarded (s.value p) x
    let q := sector p (radix h) (y/radix h+1)
    let j := y%radix h
    have r : j < radix h := Nat.mod_lt _ (radix_pos _)
    simp only [active_eq a h f.pos.ne' f.head nz ne]
    by_cases empty : b.value q = 0
    · obtain ⟨size',w',_⟩ := rise_spec b q j room.head
      have step := w'.apart h
      have fit := (root.hold size').lower (Nat.zero_le _)
      have g := ih pw.previous fit (family.rise lt w') which
      have eq : descend ((a,b),h,p,y) =
          (((a,(rise (b,q,j)).1),h,sector p (radix h) 0,y/radix h),185) :=
        empty_eq pw.previous empty room.head
      dsimp only [b,q,j,y] at eq
      simp only [eq]
      refine ⟨g.powers,g.size.trans (size'.trans size),
        v.extend hx w nz ne (step.chain g.unchanged)
          (family.missing lt empty w' g.valid g.unchanged),
        newRoot.trans ((step.up which).trans (g.unchanged.up (Nat.zero_le _))),?_⟩
      have := g.price
      dsimp only [b,q,j,y] at this
      omega
    have g := ih pw.previous room sub r
    have eq : descend ((a,b),h,p,y) = (((a,b),h,q,j),43) :=
      occupied_eq pw.previous empty
    dsimp only [b,q,j,y] at eq
    simp only [eq]
    refine ⟨g.powers,g.size.trans size,
      v.extend hx w nz ne g.unchanged.extrema
        (family.occupied lt (family.nonempty lt empty) g.valid g.unchanged),
      newRoot.trans (g.unchanged.up which),?_⟩
    have := g.price
    dsimp only [b,q,j,y] at this
    simp only [Nat.succ_eq_add_one] at this
    omega

theorem addKey_spec (pw : Powers a h) (f : Fits s p h) (v : Tree s.value p h S)
    (hx : x < radix h) :
    Gives a s p h (insert x S) (addKey ((a,s),h,p,x)) :=
  work_spec pw f v hx

end GMP.Search.VEB

