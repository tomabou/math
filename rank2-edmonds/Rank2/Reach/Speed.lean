import Rank2.Reach.Height

/-! The costed construction uses the warm rank solver with any
cubic bound. No circular dependence on the batch or local stages. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Reach
open Matrix Transfer Pencil Run Polynomial Elim

variable {m d w t n h G : ℕ} {P : ℕ[X]} {I J : Type}

theorem raise_stage {q : Stage d n n m} (hq : Stage.Achieves q 2 0 t P) (hw : t ≤ w) :
    Stage.Achieves q 2 0 w P := by
  intro K _ _ g b h z a s x hz ha hx hc
  obtain ⟨y,hy,he⟩ := hq K g b h z a s x hz ha hx hc
  exact ⟨y,hy.weaken hw le_rfl,he⟩

theorem raise_align {q : Align m d} (hq : Merge.Aligns q t P) (hw : t ≤ w) :
    Merge.Aligns q w P := by
  intro K _ _ g b h z a hz ha
  obtain ⟨y,hy,he⟩ := hq K g b h z a hz ha
  exact ⟨y,hy.weaken hw le_rfl,he⟩

theorem raise_elim [Fintype I] [Fintype J] {q : Solve I J}
    (hq : Gauss q t n G) (hw : t ≤ w) : Gauss q w n G := by
  intro K _ _ g h Y hy
  obtain ⟨r,R,hh,he⟩ := hq K g h Y hy
  exact ⟨r,R,hh.weaken hw le_rfl,he⟩

theorem raise_finds {q : Build d m J} (hq : Finds q t P) (hw : t ≤ w) : Finds q w P := by
  intro K _ _ g b h z B D hz hb hd
  obtain ⟨Y,f,hh,he⟩ := hq K g b h z B D hz hb hd
  exact ⟨Y,f,hh.weaken hw le_rfl,he⟩

theorem fee {D : ℝ} (_hD : 0 ≤ D) (ht : (t:ℝ) ≤ D*(n:ℝ)^(3:ℝ))
    (hn : n ≤ dim m) : t ≤ ⌈D⌉₊ * dim m^3 := by
  rw [show (3:ℝ) = ((3:ℕ):ℝ) from rfl,Real.rpow_natCast] at ht
  have h : (t:ℝ) ≤ (⌈D⌉₊:ℝ)*(dim m:ℝ)^3 :=
    ht.trans (mul_le_mul (Nat.le_ceil D) (by gcongr) (by positivity) (by positivity))
  exact_mod_cast h

theorem bound (C m : ℕ) :
    totalW m (C*dim m^3) ≤ 1000000*C*width m^6 := by
  have hp : 0 < width m := by unfold width; omega
  have h₁ : m ≤ width m := by unfold width; omega
  have h₃ := Nat.pow_le_pow_right hp (by decide : 3 ≤ 6)
  have h₄ := Nat.pow_le_pow_right hp (by decide : 4 ≤ 6)
  unfold totalW nextW seekW dim
  calc
    _ ≤ 2*(C*(4*width m)^3)+width m*2*
        (6*(C*(4*width m)^3)+93*(4*width m)^2*(C*(4*width m)^3)) := by gcongr
    _ ≤ _ := by
      have hu := Nat.mul_le_mul_left C h₃
      have hv := Nat.mul_le_mul_left C h₄
      ring_nf at hu hv ⊢
      omega


theorem kits (hwarm : Stage.Warm (1/2)) :
    ∃ (l C G : ℕ) (P Q : ℕ[X]), ∀ d m : ℕ, l*width m^2 ≤ d →
      ∃ kit : Tools d m, Fits kit (C*dim m^3) G P Q := by
  have hga : SpeedElim 3 := by
    rw [show (3:ℝ) = 9/4+3/4 by ring]
    exact speed_of_square (by norm_num) (MM.square (by norm_num))
  obtain ⟨G,E,he,he'⟩ := hga
  obtain ⟨l,U,P,hu,hu'⟩ := hwarm
  obtain ⟨j,V,Q,hv,hv'⟩ := Merge.many 2 (show (0:ℝ) < 3/4 by norm_num)
  let H := V*(width 2:ℝ)^(1+(3:ℝ)/4)
  have hH : 0 < H := by
    have : 0 < width 2 := by decide
    unfold H; positivity
  let C := 100+⌈E⌉₊+⌈U⌉₊+⌈H⌉₊
  refine ⟨l+j*width 2,C,G,P,Q,?_⟩
  intro d m hd
  rw [Nat.add_mul] at hd
  have hn := size_pos m
  have hx : width m ≤ dim m := by unfold dim; omega
  have h₀ : 0 < width m := by unfold width; omega
  have h₁ : j*width 2 ≤ d := (Nat.le_mul_of_pos_right _ (Nat.pow_pos h₀ (n:=2))).trans (by omega)
  have h₂ : Stage.Size d (side m) (side m) m l :=
    ⟨size_side _,size_side _,by omega⟩
  obtain ⟨q,w,hq,hw⟩ := hu' _ _ _ _ h₂
  obtain ⟨p,t,hp,ht⟩ := hv' d m 2 h₁
  obtain ⟨e,r,ha,hr⟩ := he' _ hn _ _ (size_fin m) (size_fin m)
  obtain ⟨f,s,hb,hb'⟩ := he' _ hn _ _ (size_line m) (size_line m)
  rw [show (5:ℝ)/2+1/2 = 3 by ring] at hw
  rw [show (9:ℝ)/4+3/4 = 3 by ring] at ht
  let kit : Tools d m := ⟨q,e,p,f⟩
  have hc : Fits kit (C*dim m^3) G P Q := by
    refine ⟨Nat.mul_le_mul_right _ (show 100 ≤ C by unfold C; omega),
      raise_stage hq ((fee hu.le hw hx).trans ?_),
      raise_elim ha ((fee he.le hr le_rfl).trans ?_),
      raise_align hp ((fee hH.le ht hx).trans ?_),
      raise_elim hb ((fee he.le hb' le_rfl).trans ?_)⟩
    all_goals apply Nat.mul_le_mul_right; unfold C; omega
  exact ⟨kit,hc⟩

theorem speed (hwarm : Stage.Warm (1/2)) : Speed := by
  obtain ⟨l,C,G,P,Q,hkits⟩ := kits hwarm
  obtain ⟨S,hs⟩ := height_bound P Q G
  refine ⟨l,1000000*C,S,?_⟩
  intro d m hd J _ hj
  obtain ⟨kit,hc⟩ := hkits d m hd
  let e := Fintype.equivFin J
  let _ : Online.Address J := ⟨Fintype.card J,fun i => (e i).val,
    fun i => (e i).isLt,fun _ _ h => e.injective (Fin.ext h)⟩
  exact ⟨collect kit J,raise_finds (finds hc hj (hs d m)) (bound _ _)⟩

end Rank2.Reach
