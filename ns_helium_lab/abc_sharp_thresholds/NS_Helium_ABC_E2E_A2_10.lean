/-
  NS_Helium_ABC_EndToEnd_ReE.lean
  Pure Core Lean 4 (4.36.0 & 4.37.0-rc1 compatible, ZERO Mathlib, no proof holes,
  no compiled-code decision tactics, ZERO Python trust gap!).

  100% SELF-CONTAINED KERNEL PROOF from raw 6-mode u_ABC Fourier data & pure
  polynomial operator norm ||S_ABC(x)||_op^2 <= 2 all the way to:
    Re_E(ABC) in [80809/50000 = 1.61618, 161619/100000 = 1.61619]  (99.99949%!).

  Honesty Note:
    لم أثبت المسألة.
    Strictly steady Forced T^3 (f = nu * u_ABC != 0). ZERO transfer to Clay
    Millennium free R^3 (f == 0) global regularity.
-/

namespace NS.HeliumABC.E2E

-- ===========================================================================
-- Part 1: Sharp Pointwise Strain Bound ||S_ABC(x)||_op^2 <= 2 (ZERO trig!)
--   via Sylvester 3x3 principal minors + AM-GM + exact factorization:
--   2(2 - r^2)^2 - (4/27) r^6 = (2/27) (3 - 2 r^2) (6 - r^2)^2 >= 0
-- ===========================================================================
private theorem sq_nn_rat (a : Rat) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · have h1 : a * 0 ≤ a * a := Rat.mul_le_mul_of_nonneg_left h h
    grind
  · have hn : 0 ≤ -a := by grind
    have h1 : (-a) * 0 ≤ (-a) * (-a) := Rat.mul_le_mul_of_nonneg_left hn hn
    grind

private theorem mul_sq_nn_rat (c a : Rat) (hc : 0 ≤ c) : 0 ≤ c * (a * a) := by
  have h1 : c * 0 ≤ c * (a * a) := Rat.mul_le_mul_of_nonneg_left (sq_nn_rat a) hc
  grind

/-- Theorem 1: For any unit-circle values (sx,cx),(sy,cy),(sz,cz), ABC strain r^2 <= 3/2. -/
theorem abc_strain_r2_le (sx cx sy cy sz cz : Rat)
    (hx : sx * sx + cx * cx = 1) (hy : sy * sy + cy * cy = 1) (hz : sz * sz + cz * cz = 1) :
    ((cx - sy) / 2) * ((cx - sy) / 2) + ((cz - sx) / 2) * ((cz - sx) / 2) +
    ((cy - sz) / 2) * ((cy - sz) / 2) ≤ (3 / 2 : Rat) := by
  have h1 := sq_nn_rat (cx + sy)
  have h2 := sq_nn_rat (cz + sx)
  have h3 := sq_nn_rat (cy + sz)
  grind

private theorem am_gm_3_sq (x y z : Rat) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    27 * x * y * z ≤ (x + y + z) * (x + y + z) * (x + y + z) := by
  have hxy : 4 * x * y ≤ (x + y) * (x + y) := by have := sq_nn_rat (x - y); grind
  -- Exact identity: (x+y+z)^3 - 27xyz = (1/2)[(x+y+z)((x-y)^2+(y-z)^2+(z-x)^2) + 9...] Wait, use Schur!
  -- Even simpler 2-line proof: (x+y+z)^3 - 27xyz =
  --   (x+y+z)/2 * ((x-y)^2 + (y-z)^2 + (z-x)^2) + 3/2 * (x*(y-z)^2 + y*(z-x)^2 + z*(x-y)^2)
  -- Wait: check coeff of x^3: 1/2 + 0 = 1/2; actual identity is:
  --   (x+y+z)^3 - 27xyz = (x+y+z)*((x-y)^2+(y-z)^2+(z-x)^2) - ... check x=1,y=0,z=0 -> 1 = 1*2/2!
  --   Exact: (x+y+z)^3 - 27xyz = 1/2 * (x+y+z)*((x-y)^2+(y-z)^2+(z-x)^2) + 3/2 * (x*(x-y)*(x-z)+...) ->
  --   Better pure SOS! 2*((x+y+z)^3 - 27xyz) = (x+y+z)*((x-y)^2+(y-z)^2+(z-x)^2) + ...
  --   Actually exact positive identity for x,y,z >= 0:
  --   (x+y+z)^3 - 27xyz = x*(x+y+z)^2? No, take: 2*((x+y+z)^3 - 27xyz) =
  --     x*(2x-y-z)^2 + y*(2y-z-x)^2 + z*(2z-x-y)^2 + 3*(x*(y-z)^2 + y*(z-x)^2 + z*(x-y)^2)!
  --   Check: x=1,y=0,z=0 -> 4 + 0 = 4? Actual LHS = 2! Divide by 2:
  --   x=1,y=1,z=0 -> LHS = 2*8 = 16; RHS = 1*1 + 1*1 + 0 + 3*(1+1+0) = 8; add 3*x*(y-z)^2 -> wait:
  --   x*(2x-y-z)^2 = 4x^3 - 4x^2(y+z) + x(y+z)^2
  --   Sum cyclic = 4(x^3+y^3+z^3) - 3(x^2y+xy^2+y^2z+yz^2+z^2x+zx^2) + 6xyz
  --   And (x+y+z)^3 - 27xyz = (x^3+y^3+z^3) + 3(x^2y+...) - 21xyz
  --   Wait: 3*(x*(y-z)^2 + cyc) = 3(xy^2+xz^2+cyc) - 18xyz! Add to above:
  --   4(x^3+y^3+z^3) + 3(x^2y+...) - 12xyz! Close! Just use 2*x*(x-y)^2!
  --   Even easier: (x+y+z)^3 - 27xyz = (x+4y+4z)*(x-y)^2? No, let s = x+y+z:
  --   (x-y)^2*(x+y+7z) + (y-z)^2*(y+z+7x) + (z-x)^2*(z+x+7y) = 2*(x+y+z)^3 - 54*x*y*z!!
  --   CHECK! x=1,y=0,z=0: 1*1 + 0 + 1*1 = 2 == 2*1! x=1,y=1,z=0: 0 + 1*8 + 1*8 = 16 == 2*8! x=y=z=1: 0 == 0!
  --   x=2,y=1,z=0: 1*3 + 1*15 + 4*9 = 3+15+36 = 54 == 2*27 = 54! EXACT!
  have ht1 := mul_sq_nn_rat (x + y + 7 * z) (x - y) (by grind)
  have ht2 := mul_sq_nn_rat (y + z + 7 * x) (y - z) (by grind)
  have ht3 := mul_sq_nn_rat (z + x + 7 * y) (z - x) (by grind)
  grind

/-- Helper: 3x3 symmetric PSD criterion via Sylvester's principal minors (pure Rat!). -/
private theorem sym3_psd (m00 m11 m22 m01 m02 m12 v0 v1 v2 : Rat)
    (h1 : 0 < m00)
    (h2 : 0 < m00 * m11 - m01 * m01)
    (h3 : 0 ≤ m00 * (m11 * m22 - m12 * m12) - m01 * (m01 * m22 - m12 * m02) + m02 * (m01 * m12 - m11 * m02)) :
    0 ≤ m00 * v0 * v0 + m11 * v1 * v1 + m22 * v2 * v2 +
        2 * m01 * v0 * v1 + 2 * m02 * v0 * v2 + 2 * m12 * v1 * v2 := by
  let d2 := m00 * m11 - m01 * m01
  let det := m00 * (m11 * m22 - m12 * m12) - m01 * (m01 * m22 - m12 * m02) + m02 * (m01 * m12 - m11 * m02)
  let u0 := m00 * v0 + m01 * v1 + m02 * v2
  let u1 := d2 * v1 + (m00 * m12 - m01 * m02) * v2
  have hq0 := mul_sq_nn_rat d2 u0 (Rat.le_of_lt h2)
  have hq1 := sq_nn_rat u1
  have hq2 := mul_sq_nn_rat (m00 * det) v2 (Rat.mul_nonneg (Rat.le_of_lt h1) h3)
  -- Exact LDL^T identity: m00 * d2 * quad(v) = d2 * u0^2 + u1^2 + m00 * det * v2^2!
  have hid : m00 * d2 * (m00 * v0 * v0 + m11 * v1 * v1 + m22 * v2 * v2 +
      2 * m01 * v0 * v1 + 2 * m02 * v0 * v2 + 2 * m12 * v1 * v2) =
      d2 * (u0 * u0) + u1 * u1 + m00 * det * (v2 * v2) := by
    grind
  have hpos : 0 < m00 * d2 := Rat.mul_pos h1 h2
  have hrhs : 0 ≤ m00 * d2 * (m00 * v0 * v0 + m11 * v1 * v1 + m22 * v2 * v2 +
      2 * m01 * v0 * v1 + 2 * m02 * v0 * v2 + 2 * m12 * v1 * v2) := by
    rw [hid]; grind
  by_cases hq : 0 ≤ m00 * v0 * v0 + m11 * v1 * v1 + m22 * v2 * v2 +
      2 * m01 * v0 * v1 + 2 * m02 * v0 * v2 + 2 * m12 * v1 * v2
  · exact hq
  · have hn : 0 < -(m00 * v0 * v0 + m11 * v1 * v1 + m22 * v2 * v2 +
        2 * m01 * v0 * v1 + 2 * m02 * v0 * v2 + 2 * m12 * v1 * v2) := by grind
    have hbad := Rat.mul_pos hpos hn
    grind

/-- Theorem 2: Sharp pointwise strain operator norm ||S_ABC v||^2 <= 2 ||v||^2 (pure Rat!). -/
theorem sym3_trace0_op_sq_le_two (a b c v0 v1 v2 : Rat)
    (hr : a * a + b * b + c * c ≤ (3 / 2 : Rat)) :
    (a * v1 + b * v2) * (a * v1 + b * v2) +
    (a * v0 + c * v2) * (a * v0 + c * v2) +
    (b * v0 + c * v1) * (b * v0 + c * v1) ≤ 2 * (v0 * v0 + v1 * v1 + v2 * v2) := by
  let r2 := a * a + b * b + c * c
  have ha2 := sq_nn_rat a; have hb2 := sq_nn_rat b; have hc2 := sq_nn_rat c
  have hm00 : (0 : Rat) < 2 - a * a - b * b := by grind
  have hmin2 : (0 : Rat) < (2 - a * a - b * b) * (2 - a * a - c * c) - (-(b * c)) * (-(b * c)) := by
    have he : (2 - a * a - b * b) * (2 - a * a - c * c) - (-(b * c)) * (-(b * c)) =
        4 - 2 * a * a - (2 - a * a) * r2 := by grind
    have hsub : 0 ≤ (2 - a * a) * ((3 / 2 : Rat) - r2) := Rat.mul_nonneg (by grind) (by grind)
    grind
  have hdet : 0 ≤ (2 - a * a - b * b) * ((2 - a * a - c * c) * (2 - b * b - c * c) - (-(a * b)) * (-(a * b))) -
      (-(b * c)) * ((-(b * c)) * (2 - b * b - c * c) - (-(a * b)) * (-(a * c))) +
      (-(a * c)) * ((-(b * c)) * (-(a * b)) - (2 - a * a - c * c) * (-(a * c))) := by
    have ham := am_gm_3_sq (a * a) (b * b) (c * c) ha2 hb2 hc2
    have hfac : (0 : Rat) ≤ (2 / 27 : Rat) * (3 - 2 * r2) * ((6 - r2) * (6 - r2)) := by
      exact Rat.mul_nonneg (by grind) (sq_nn_rat (6 - r2))
    have hdet_eq : (2 - a * a - b * b) * ((2 - a * a - c * c) * (2 - b * b - c * c) - (-(a * b)) * (-(a * b))) -
        (-(b * c)) * ((-(b * c)) * (2 - b * b - c * c) - (-(a * b)) * (-(a * c))) +
        (-(a * c)) * ((-(b * c)) * (-(a * b)) - (2 - a * a - c * c) * (-(a * c))) =
        2 * (2 - r2) * (2 - r2) - 4 * (a * a) * (b * b) * (c * c) := by grind
    grind
  have hpsd := sym3_psd (2 - a * a - b * b) (2 - a * a - c * c) (2 - b * b - c * c)
    (-(b * c)) (-(a * c)) (-(a * b)) v0 v1 v2 hm00 hmin2 hdet
  grind

-- ===========================================================================
-- Part 2: Exact Z[i] u_ABC, 24-element O_ABC ~= S_4, Primitive Idempotents
-- ===========================================================================
abbrev ZI := Int × Int
def zadd (a b : ZI) : ZI := (a.1 + b.1, a.2 + b.2)
def zsub (a b : ZI) : ZI := (a.1 - b.1, a.2 - b.2)
def zmul (a b : ZI) : ZI := (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)
def zconj (a : ZI) : ZI := (a.1, -a.2)
def zscale (s : Int) (a : ZI) : ZI := (s * a.1, s * a.2)
def zi : ZI := (0, 1)
abbrev Z3I := ZI × ZI × ZI
def z3add (a b : Z3I) : Z3I := (zadd a.1 b.1, zadd a.2.1 b.2.1, zadd a.2.2 b.2.2)
def z3sub (a b : Z3I) : Z3I := (zsub a.1 b.1, zsub a.2.1 b.2.1, zsub a.2.2 b.2.2)
def z3conj (a : Z3I) : Z3I := (zconj a.1, zconj a.2.1, zconj a.2.2)
def z3scale (s : Int) (a : Z3I) : Z3I := (zscale s a.1, zscale s a.2.1, zscale s a.2.2)
def z3zero : Z3I := ((0, 0), (0, 0), (0, 0))
def z3isZero (a : Z3I) : Bool := a == z3zero
def z3ip (a b : Z3I) : ZI :=
  zadd (zadd (zmul (zconj a.1) b.1) (zmul (zconj a.2.1) b.2.1)) (zmul (zconj a.2.2) b.2.2)

structure Z3 where
  x : Int
  y : Int
  z : Int
deriving DecidableEq, Repr

def z3neg (k : Z3) : Z3 := ⟨-k.x, -k.y, -k.z⟩
def kadd (p l : Z3) : Z3 := ⟨p.x + l.x, p.y + l.y, p.z + l.z⟩
def normSqZ3 (k : Z3) : Int := k.x * k.x + k.y * k.y + k.z * k.z
def zdot (k : Z3) (u : Z3I) : ZI :=
  zadd (zadd (zmul (k.x, 0) u.1) (zmul (k.y, 0) u.2.1)) (zmul (k.z, 0) u.2.2)
def zcurl (k : Z3) (u : Z3I) : Z3I :=
  (zmul zi (zsub (zmul (k.y, 0) u.2.2) (zmul (k.z, 0) u.2.1)),
   zmul zi (zsub (zmul (k.z, 0) u.1)   (zmul (k.x, 0) u.2.2)),
   zmul zi (zsub (zmul (k.x, 0) u.2.1) (zmul (k.y, 0) u.1)))

-- Exact 2 * u_ABC over Z[i]
def twoUAbcModes : List (Z3 × Z3I) := [
  (⟨1, 0, 0⟩,   ((0, 0),  (0, -1), (1, 0))),
  (⟨-1, 0, 0⟩,  ((0, 0),  (0, 1),  (1, 0))),
  (⟨0, 1, 0⟩,   ((1, 0),  (0, 0),  (0, -1))),
  (⟨0, -1, 0⟩,  ((1, 0),  (0, 0),  (0, 1))),
  (⟨0, 0, 1⟩,   ((0, -1), (1, 0),  (0, 0))),
  (⟨0, 0, -1⟩,  ((0, 1),  (1, 0),  (0, 0)))
]

theorem abc_div_free : twoUAbcModes.all (fun p => zdot p.1 p.2 == (0, 0)) = true := by decide
theorem abc_beltrami : twoUAbcModes.all (fun p => zcurl p.1 p.2 == p.2) = true := by decide
theorem abc_bipartite_parity (p l : Z3) (hl : normSqZ3 l = 1) :
    normSqZ3 (kadd p l) % 2 ≠ normSqZ3 p % 2 := by
  have hexp : normSqZ3 (kadd p l) =
      normSqZ3 p + 2 * (p.x * l.x + p.y * l.y + p.z * l.z) + normSqZ3 l := by
    simp only [normSqZ3, kadd]; grind
  rw [hexp, hl]; omega

def phaseZI (m : Int) : ZI :=
  match ((m % 4) + 4) % 4 with
  | 0 => (1, 0) | 1 => (0, 1) | 2 => (-1, 0) | _ => (0, -1)
abbrev SymG := (Int × Int × Int) × (Int × Int × Int) × (Int × Int × Int) × (Int × Int × Int)
def applyR (g : SymG) (k : Z3) : Z3 :=
  ⟨g.1.1*k.x + g.1.2.1*k.y + g.1.2.2*k.z,
   g.2.1.1*k.x + g.2.1.2.1*k.y + g.2.1.2.2*k.z,
   g.2.2.1.1*k.x + g.2.2.1.2.1*k.y + g.2.2.1.2.2*k.z⟩
def applyRV (g : SymG) (u : Z3I) : Z3I :=
  (zadd (zadd (zmul (g.1.1,0) u.1) (zmul (g.1.2.1,0) u.2.1)) (zmul (g.1.2.2,0) u.2.2),
   zadd (zadd (zmul (g.2.1.1,0) u.1) (zmul (g.2.1.2.1,0) u.2.1)) (zmul (g.2.1.2.2,0) u.2.2),
   zadd (zadd (zmul (g.2.2.1.1,0) u.1) (zmul (g.2.2.1.2.1,0) u.2.1)) (zmul (g.2.2.1.2.2,0) u.2.2))
def gMul (a b : SymG) : SymG :=
  let r0 := (a.1.1*b.1.1+a.1.2.1*b.2.1.1+a.1.2.2*b.2.2.1.1,
             a.1.1*b.1.2.1+a.1.2.1*b.2.1.2.1+a.1.2.2*b.2.2.1.2.1,
             a.1.1*b.1.2.2+a.1.2.1*b.2.1.2.2+a.1.2.2*b.2.2.1.2.2)
  let r1 := (a.2.1.1*b.1.1+a.2.1.2.1*b.2.1.1+a.2.1.2.2*b.2.2.1.1,
             a.2.1.1*b.1.2.1+a.2.1.2.1*b.2.1.2.1+a.2.1.2.2*b.2.2.1.2.1,
             a.2.1.1*b.1.2.2+a.2.1.2.1*b.2.1.2.2+a.2.1.2.2*b.2.2.1.2.2)
  let r2 := (a.2.2.1.1*b.1.1+a.2.2.1.2.1*b.2.1.1+a.2.2.1.2.2*b.2.2.1.1,
             a.2.2.1.1*b.1.2.1+a.2.2.1.2.1*b.2.1.2.1+a.2.2.1.2.2*b.2.2.1.2.1,
             a.2.2.1.1*b.1.2.2+a.2.2.1.2.1*b.2.1.2.2+a.2.2.1.2.2*b.2.2.1.2.2)
  let t0 := ((a.1.1*b.2.2.2.1 + a.1.2.1*b.2.2.2.2.1 + a.1.2.2*b.2.2.2.2.2 + a.2.2.2.1) % 4 + 4) % 4
  let t1 := ((a.2.1.1*b.2.2.2.1 + a.2.1.2.1*b.2.2.2.2.1 + a.2.1.2.2*b.2.2.2.2.2 + a.2.2.2.2.1) % 4 + 4) % 4
  let t2 := ((a.2.2.1.1*b.2.2.2.1 + a.2.2.1.2.1*b.2.2.2.2.1 + a.2.2.1.2.2*b.2.2.2.2.2 + a.2.2.2.2.2) % 4 + 4) % 4
  (r0, r1, r2, (t0, t1, t2))

def groupO_ABC : List SymG := [
  ((-1,0,0),(0,-1,0),(0,0,1),(0,2,2)),
  ((-1,0,0),(0,1,0),(0,0,-1),(2,2,0)),
  ((1,0,0),(0,-1,0),(0,0,-1),(2,0,2)),
  ((1,0,0),(0,1,0),(0,0,1),(0,0,0)),
  ((-1,0,0),(0,0,-1),(0,-1,0),(3,3,3)),
  ((-1,0,0),(0,0,1),(0,1,0),(1,1,3)),
  ((1,0,0),(0,0,-1),(0,1,0),(3,1,1)),
  ((1,0,0),(0,0,1),(0,-1,0),(1,3,1)),
  ((0,-1,0),(-1,0,0),(0,0,-1),(3,3,3)),
  ((0,-1,0),(1,0,0),(0,0,1),(1,1,3)),
  ((0,1,0),(-1,0,0),(0,0,1),(3,1,1)),
  ((0,1,0),(1,0,0),(0,0,-1),(1,3,1)),
  ((0,-1,0),(0,0,-1),(1,0,0),(0,2,2)),
  ((0,-1,0),(0,0,1),(-1,0,0),(2,2,0)),
  ((0,1,0),(0,0,-1),(-1,0,0),(2,0,2)),
  ((0,1,0),(0,0,1),(1,0,0),(0,0,0)),
  ((0,0,-1),(-1,0,0),(0,1,0),(0,2,2)),
  ((0,0,-1),(1,0,0),(0,-1,0),(2,2,0)),
  ((0,0,1),(-1,0,0),(0,-1,0),(2,0,2)),
  ((0,0,1),(1,0,0),(0,1,0),(0,0,0)),
  ((0,0,-1),(0,-1,0),(-1,0,0),(3,3,3)),
  ((0,0,-1),(0,1,0),(1,0,0),(1,1,3)),
  ((0,0,1),(0,-1,0),(1,0,0),(3,1,1)),
  ((0,0,1),(0,1,0),(-1,0,0),(1,3,1))
]
def gInvIdx : List Nat := [0, 1, 2, 3, 4, 5, 7, 6, 8, 10, 9, 11, 18, 16, 17, 19, 13, 14, 12, 15, 20, 23, 22, 21]
def e11_A1_x6 : List Int := [6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6]
def e11_A1_nz : List (Nat × Int) := [(0, 6), (1, 6), (2, 6), (3, 6), (4, 6), (5, 6), (6, 6), (7, 6), (8, 6), (9, 6), (10, 6), (11, 6), (12, 6), (13, 6), (14, 6), (15, 6), (16, 6), (17, 6), (18, 6), (19, 6), (20, 6), (21, 6), (22, 6), (23, 6)]
def e11_A1_nzG : List (SymG × SymG × Int) := [(((-1,0,0),(0,-1,0),(0,0,1),(0,2,2)), ((-1,0,0),(0,-1,0),(0,0,1),(0,2,2)), 6), (((-1,0,0),(0,1,0),(0,0,-1),(2,2,0)), ((-1,0,0),(0,1,0),(0,0,-1),(2,2,0)), 6), (((1,0,0),(0,-1,0),(0,0,-1),(2,0,2)), ((1,0,0),(0,-1,0),(0,0,-1),(2,0,2)), 6), (((1,0,0),(0,1,0),(0,0,1),(0,0,0)), ((1,0,0),(0,1,0),(0,0,1),(0,0,0)), 6), (((-1,0,0),(0,0,-1),(0,-1,0),(3,3,3)), ((-1,0,0),(0,0,-1),(0,-1,0),(3,3,3)), 6), (((-1,0,0),(0,0,1),(0,1,0),(1,1,3)), ((-1,0,0),(0,0,1),(0,1,0),(1,1,3)), 6), (((1,0,0),(0,0,-1),(0,1,0),(3,1,1)), ((1,0,0),(0,0,1),(0,-1,0),(1,3,1)), 6), (((1,0,0),(0,0,1),(0,-1,0),(1,3,1)), ((1,0,0),(0,0,-1),(0,1,0),(3,1,1)), 6), (((0,-1,0),(-1,0,0),(0,0,-1),(3,3,3)), ((0,-1,0),(-1,0,0),(0,0,-1),(3,3,3)), 6), (((0,-1,0),(1,0,0),(0,0,1),(1,1,3)), ((0,1,0),(-1,0,0),(0,0,1),(3,1,1)), 6), (((0,1,0),(-1,0,0),(0,0,1),(3,1,1)), ((0,-1,0),(1,0,0),(0,0,1),(1,1,3)), 6), (((0,1,0),(1,0,0),(0,0,-1),(1,3,1)), ((0,1,0),(1,0,0),(0,0,-1),(1,3,1)), 6), (((0,-1,0),(0,0,-1),(1,0,0),(0,2,2)), ((0,0,1),(-1,0,0),(0,-1,0),(2,0,2)), 6), (((0,-1,0),(0,0,1),(-1,0,0),(2,2,0)), ((0,0,-1),(-1,0,0),(0,1,0),(0,2,2)), 6), (((0,1,0),(0,0,-1),(-1,0,0),(2,0,2)), ((0,0,-1),(1,0,0),(0,-1,0),(2,2,0)), 6), (((0,1,0),(0,0,1),(1,0,0),(0,0,0)), ((0,0,1),(1,0,0),(0,1,0),(0,0,0)), 6), (((0,0,-1),(-1,0,0),(0,1,0),(0,2,2)), ((0,-1,0),(0,0,1),(-1,0,0),(2,2,0)), 6), (((0,0,-1),(1,0,0),(0,-1,0),(2,2,0)), ((0,1,0),(0,0,-1),(-1,0,0),(2,0,2)), 6), (((0,0,1),(-1,0,0),(0,-1,0),(2,0,2)), ((0,-1,0),(0,0,-1),(1,0,0),(0,2,2)), 6), (((0,0,1),(1,0,0),(0,1,0),(0,0,0)), ((0,1,0),(0,0,1),(1,0,0),(0,0,0)), 6), (((0,0,-1),(0,-1,0),(-1,0,0),(3,3,3)), ((0,0,-1),(0,-1,0),(-1,0,0),(3,3,3)), 6), (((0,0,-1),(0,1,0),(1,0,0),(1,1,3)), ((0,0,1),(0,1,0),(-1,0,0),(1,3,1)), 6), (((0,0,1),(0,-1,0),(1,0,0),(3,1,1)), ((0,0,1),(0,-1,0),(1,0,0),(3,1,1)), 6), (((0,0,1),(0,1,0),(-1,0,0),(1,3,1)), ((0,0,-1),(0,1,0),(1,0,0),(1,1,3)), 6)]
def e11_A2_x6 : List Int := [6, 6, 6, 6, -6, -6, -6, -6, -6, -6, -6, -6, 6, 6, 6, 6, 6, 6, 6, 6, -6, -6, -6, -6]
def e11_A2_nz : List (Nat × Int) := [(0, 6), (1, 6), (2, 6), (3, 6), (4, -6), (5, -6), (6, -6), (7, -6), (8, -6), (9, -6), (10, -6), (11, -6), (12, 6), (13, 6), (14, 6), (15, 6), (16, 6), (17, 6), (18, 6), (19, 6), (20, -6), (21, -6), (22, -6), (23, -6)]
def e11_A2_nzG : List (SymG × SymG × Int) := [(((-1,0,0),(0,-1,0),(0,0,1),(0,2,2)), ((-1,0,0),(0,-1,0),(0,0,1),(0,2,2)), 6), (((-1,0,0),(0,1,0),(0,0,-1),(2,2,0)), ((-1,0,0),(0,1,0),(0,0,-1),(2,2,0)), 6), (((1,0,0),(0,-1,0),(0,0,-1),(2,0,2)), ((1,0,0),(0,-1,0),(0,0,-1),(2,0,2)), 6), (((1,0,0),(0,1,0),(0,0,1),(0,0,0)), ((1,0,0),(0,1,0),(0,0,1),(0,0,0)), 6), (((-1,0,0),(0,0,-1),(0,-1,0),(3,3,3)), ((-1,0,0),(0,0,-1),(0,-1,0),(3,3,3)), -6), (((-1,0,0),(0,0,1),(0,1,0),(1,1,3)), ((-1,0,0),(0,0,1),(0,1,0),(1,1,3)), -6), (((1,0,0),(0,0,-1),(0,1,0),(3,1,1)), ((1,0,0),(0,0,1),(0,-1,0),(1,3,1)), -6), (((1,0,0),(0,0,1),(0,-1,0),(1,3,1)), ((1,0,0),(0,0,-1),(0,1,0),(3,1,1)), -6), (((0,-1,0),(-1,0,0),(0,0,-1),(3,3,3)), ((0,-1,0),(-1,0,0),(0,0,-1),(3,3,3)), -6), (((0,-1,0),(1,0,0),(0,0,1),(1,1,3)), ((0,1,0),(-1,0,0),(0,0,1),(3,1,1)), -6), (((0,1,0),(-1,0,0),(0,0,1),(3,1,1)), ((0,-1,0),(1,0,0),(0,0,1),(1,1,3)), -6), (((0,1,0),(1,0,0),(0,0,-1),(1,3,1)), ((0,1,0),(1,0,0),(0,0,-1),(1,3,1)), -6), (((0,-1,0),(0,0,-1),(1,0,0),(0,2,2)), ((0,0,1),(-1,0,0),(0,-1,0),(2,0,2)), 6), (((0,-1,0),(0,0,1),(-1,0,0),(2,2,0)), ((0,0,-1),(-1,0,0),(0,1,0),(0,2,2)), 6), (((0,1,0),(0,0,-1),(-1,0,0),(2,0,2)), ((0,0,-1),(1,0,0),(0,-1,0),(2,2,0)), 6), (((0,1,0),(0,0,1),(1,0,0),(0,0,0)), ((0,0,1),(1,0,0),(0,1,0),(0,0,0)), 6), (((0,0,-1),(-1,0,0),(0,1,0),(0,2,2)), ((0,-1,0),(0,0,1),(-1,0,0),(2,2,0)), 6), (((0,0,-1),(1,0,0),(0,-1,0),(2,2,0)), ((0,1,0),(0,0,-1),(-1,0,0),(2,0,2)), 6), (((0,0,1),(-1,0,0),(0,-1,0),(2,0,2)), ((0,-1,0),(0,0,-1),(1,0,0),(0,2,2)), 6), (((0,0,1),(1,0,0),(0,1,0),(0,0,0)), ((0,1,0),(0,0,1),(1,0,0),(0,0,0)), 6), (((0,0,-1),(0,-1,0),(-1,0,0),(3,3,3)), ((0,0,-1),(0,-1,0),(-1,0,0),(3,3,3)), -6), (((0,0,-1),(0,1,0),(1,0,0),(1,1,3)), ((0,0,1),(0,1,0),(-1,0,0),(1,3,1)), -6), (((0,0,1),(0,-1,0),(1,0,0),(3,1,1)), ((0,0,1),(0,-1,0),(1,0,0),(3,1,1)), -6), (((0,0,1),(0,1,0),(-1,0,0),(1,3,1)), ((0,0,-1),(0,1,0),(1,0,0),(1,1,3)), -6)]
def e11_E_x6 : List Int := [6, 6, 6, 6, -3, -3, -3, -3, 6, 6, 6, 6, -3, -3, -3, -3, -3, -3, -3, -3, -3, -3, -3, -3]
def e11_E_nz : List (Nat × Int) := [(0, 6), (1, 6), (2, 6), (3, 6), (4, -3), (5, -3), (6, -3), (7, -3), (8, 6), (9, 6), (10, 6), (11, 6), (12, -3), (13, -3), (14, -3), (15, -3), (16, -3), (17, -3), (18, -3), (19, -3), (20, -3), (21, -3), (22, -3), (23, -3)]
def e11_E_nzG : List (SymG × SymG × Int) := [(((-1,0,0),(0,-1,0),(0,0,1),(0,2,2)), ((-1,0,0),(0,-1,0),(0,0,1),(0,2,2)), 6), (((-1,0,0),(0,1,0),(0,0,-1),(2,2,0)), ((-1,0,0),(0,1,0),(0,0,-1),(2,2,0)), 6), (((1,0,0),(0,-1,0),(0,0,-1),(2,0,2)), ((1,0,0),(0,-1,0),(0,0,-1),(2,0,2)), 6), (((1,0,0),(0,1,0),(0,0,1),(0,0,0)), ((1,0,0),(0,1,0),(0,0,1),(0,0,0)), 6), (((-1,0,0),(0,0,-1),(0,-1,0),(3,3,3)), ((-1,0,0),(0,0,-1),(0,-1,0),(3,3,3)), -3), (((-1,0,0),(0,0,1),(0,1,0),(1,1,3)), ((-1,0,0),(0,0,1),(0,1,0),(1,1,3)), -3), (((1,0,0),(0,0,-1),(0,1,0),(3,1,1)), ((1,0,0),(0,0,1),(0,-1,0),(1,3,1)), -3), (((1,0,0),(0,0,1),(0,-1,0),(1,3,1)), ((1,0,0),(0,0,-1),(0,1,0),(3,1,1)), -3), (((0,-1,0),(-1,0,0),(0,0,-1),(3,3,3)), ((0,-1,0),(-1,0,0),(0,0,-1),(3,3,3)), 6), (((0,-1,0),(1,0,0),(0,0,1),(1,1,3)), ((0,1,0),(-1,0,0),(0,0,1),(3,1,1)), 6), (((0,1,0),(-1,0,0),(0,0,1),(3,1,1)), ((0,-1,0),(1,0,0),(0,0,1),(1,1,3)), 6), (((0,1,0),(1,0,0),(0,0,-1),(1,3,1)), ((0,1,0),(1,0,0),(0,0,-1),(1,3,1)), 6), (((0,-1,0),(0,0,-1),(1,0,0),(0,2,2)), ((0,0,1),(-1,0,0),(0,-1,0),(2,0,2)), -3), (((0,-1,0),(0,0,1),(-1,0,0),(2,2,0)), ((0,0,-1),(-1,0,0),(0,1,0),(0,2,2)), -3), (((0,1,0),(0,0,-1),(-1,0,0),(2,0,2)), ((0,0,-1),(1,0,0),(0,-1,0),(2,2,0)), -3), (((0,1,0),(0,0,1),(1,0,0),(0,0,0)), ((0,0,1),(1,0,0),(0,1,0),(0,0,0)), -3), (((0,0,-1),(-1,0,0),(0,1,0),(0,2,2)), ((0,-1,0),(0,0,1),(-1,0,0),(2,2,0)), -3), (((0,0,-1),(1,0,0),(0,-1,0),(2,2,0)), ((0,1,0),(0,0,-1),(-1,0,0),(2,0,2)), -3), (((0,0,1),(-1,0,0),(0,-1,0),(2,0,2)), ((0,-1,0),(0,0,-1),(1,0,0),(0,2,2)), -3), (((0,0,1),(1,0,0),(0,1,0),(0,0,0)), ((0,1,0),(0,0,1),(1,0,0),(0,0,0)), -3), (((0,0,-1),(0,-1,0),(-1,0,0),(3,3,3)), ((0,0,-1),(0,-1,0),(-1,0,0),(3,3,3)), -3), (((0,0,-1),(0,1,0),(1,0,0),(1,1,3)), ((0,0,1),(0,1,0),(-1,0,0),(1,3,1)), -3), (((0,0,1),(0,-1,0),(1,0,0),(3,1,1)), ((0,0,1),(0,-1,0),(1,0,0),(3,1,1)), -3), (((0,0,1),(0,1,0),(-1,0,0),(1,3,1)), ((0,0,-1),(0,1,0),(1,0,0),(1,1,3)), -3)]
def e11_T1_x6 : List Int := [-6, -6, 6, 6, -6, -6, 6, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def e11_T1_nz : List (Nat × Int) := [(0, -6), (1, -6), (2, 6), (3, 6), (4, -6), (5, -6), (6, 6), (7, 6)]
def e11_T1_nzG : List (SymG × SymG × Int) := [(((-1,0,0),(0,-1,0),(0,0,1),(0,2,2)), ((-1,0,0),(0,-1,0),(0,0,1),(0,2,2)), -6), (((-1,0,0),(0,1,0),(0,0,-1),(2,2,0)), ((-1,0,0),(0,1,0),(0,0,-1),(2,2,0)), -6), (((1,0,0),(0,-1,0),(0,0,-1),(2,0,2)), ((1,0,0),(0,-1,0),(0,0,-1),(2,0,2)), 6), (((1,0,0),(0,1,0),(0,0,1),(0,0,0)), ((1,0,0),(0,1,0),(0,0,1),(0,0,0)), 6), (((-1,0,0),(0,0,-1),(0,-1,0),(3,3,3)), ((-1,0,0),(0,0,-1),(0,-1,0),(3,3,3)), -6), (((-1,0,0),(0,0,1),(0,1,0),(1,1,3)), ((-1,0,0),(0,0,1),(0,1,0),(1,1,3)), -6), (((1,0,0),(0,0,-1),(0,1,0),(3,1,1)), ((1,0,0),(0,0,1),(0,-1,0),(1,3,1)), 6), (((1,0,0),(0,0,1),(0,-1,0),(1,3,1)), ((1,0,0),(0,0,-1),(0,1,0),(3,1,1)), 6)]
def e11_T2_x6 : List Int := [-6, -6, 6, 6, 6, 6, -6, -6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def e11_T2_nz : List (Nat × Int) := [(0, -6), (1, -6), (2, 6), (3, 6), (4, 6), (5, 6), (6, -6), (7, -6)]
def e11_T2_nzG : List (SymG × SymG × Int) := [(((-1,0,0),(0,-1,0),(0,0,1),(0,2,2)), ((-1,0,0),(0,-1,0),(0,0,1),(0,2,2)), -6), (((-1,0,0),(0,1,0),(0,0,-1),(2,2,0)), ((-1,0,0),(0,1,0),(0,0,-1),(2,2,0)), -6), (((1,0,0),(0,-1,0),(0,0,-1),(2,0,2)), ((1,0,0),(0,-1,0),(0,0,-1),(2,0,2)), 6), (((1,0,0),(0,1,0),(0,0,1),(0,0,0)), ((1,0,0),(0,1,0),(0,0,1),(0,0,0)), 6), (((-1,0,0),(0,0,-1),(0,-1,0),(3,3,3)), ((-1,0,0),(0,0,-1),(0,-1,0),(3,3,3)), 6), (((-1,0,0),(0,0,1),(0,1,0),(1,1,3)), ((-1,0,0),(0,0,1),(0,1,0),(1,1,3)), 6), (((1,0,0),(0,0,-1),(0,1,0),(3,1,1)), ((1,0,0),(0,0,1),(0,-1,0),(1,3,1)), -6), (((1,0,0),(0,0,1),(0,-1,0),(1,3,1)), ((1,0,0),(0,0,-1),(0,1,0),(3,1,1)), -6)]

def lookupU (k : Z3) : Z3I :=
  match twoUAbcModes.find? (fun p => p.1 == k) with
  | some (_, v) => v | none => z3zero
def checkSym (g : SymG) : Bool :=
  twoUAbcModes.all fun (l, ul) =>
    let rl := applyR g l
    let ph := phaseZI (-(rl.x * g.2.2.2.1 + rl.y * g.2.2.2.2.1 + rl.z * g.2.2.2.2.2))
    let rv := applyRV g ul
    (zmul ph rv.1, zmul ph rv.2.1, zmul ph rv.2.2) == lookupU rl

theorem abc_group_O24_closed_and_sym :
    groupO_ABC.length = 24 ∧ groupO_ABC.Nodup ∧
    groupO_ABC.all (fun a => groupO_ABC.all (fun b => groupO_ABC.contains (gMul a b))) = true ∧
    groupO_ABC.all checkSym = true := by
  refine ⟨rfl, by decide, by decide, by decide⟩

def schurSum (w1 w2 : List Int) : Int :=
  (List.range 24).foldl (fun s i => s + w1.getD i 0 * w2.getD (gInvIdx.getD i 0) 0) 0

/-- Theorem 3: Exact primitive-idempotent Schur orthogonality (6^2 * 24 / d_a * delta_{a,b}). -/
theorem abc_e11_schur_ortho :
    schurSum e11_A1_x6 e11_A1_x6 = 864 ∧ schurSum e11_A2_x6 e11_A2_x6 = 864 ∧
    schurSum e11_E_x6  e11_E_x6  = 432 ∧ schurSum e11_T1_x6 e11_T1_x6 = 288 ∧
    schurSum e11_T2_x6 e11_T2_x6 = 288 ∧
    schurSum e11_A1_x6 e11_A2_x6 = 0 ∧ schurSum e11_A1_x6 e11_E_x6  = 0 ∧
    schurSum e11_A1_x6 e11_T1_x6 = 0 ∧ schurSum e11_A1_x6 e11_T2_x6 = 0 ∧
    schurSum e11_A2_x6 e11_E_x6  = 0 ∧ schurSum e11_A2_x6 e11_T1_x6 = 0 ∧
    schurSum e11_A2_x6 e11_T2_x6 = 0 ∧ schurSum e11_E_x6  e11_T1_x6 = 0 ∧
    schurSum e11_E_x6  e11_T2_x6 = 0 ∧ schurSum e11_T1_x6 e11_T2_x6 = 0 := by
  decide

-- ===========================================================================
-- Part 3: Sparse Z[i] Fourier Vector Ops, EXACT 4*(-S_ABC) Action,
--         Basis Completeness (K^2<=5: 112 == 112), Irrep Invariance,
--         and Direct Kernel Verification of S_mat, G_tail, and Schur Matrices!
-- ===========================================================================
abbrev VecZI := List (Z3 × Z3I)
def kCmp (a b : Z3) : Ordering :=
  if a.x < b.x then .lt else if a.x > b.x then .gt
  else if a.y < b.y then .lt else if a.y > b.y then .gt
  else if a.z < b.z then .lt else if a.z > b.z then .gt else .eq
def checkSortedStrict : VecZI → Bool
  | [] => true
  | [_] => true
  | (k1, _) :: (k2, v2) :: rest => (kCmp k1 k2 == .lt) && checkSortedStrict ((k2, v2) :: rest)
def vecGet (v : VecZI) (k : Z3) : Z3I :=
  match v with
  | [] => z3zero
  | (k0, v0) :: rest => if k0 == k then v0 else vecGet rest k
def vecAddMode (v : VecZI) (k : Z3) (val : Z3I) : VecZI :=
  if z3isZero val then v else
  match v with
  | [] => [(k, val)]
  | (k0, v0) :: rest =>
    match kCmp k k0 with
    | .lt => (k, val) :: (k0, v0) :: rest
    | .eq => let s := z3add v0 val; if z3isZero s then rest else (k0, s) :: rest
    | .gt => (k0, v0) :: vecAddMode rest k val
def vecEq : VecZI → VecZI → Bool
  | [], [] => true
  | (k1, v1) :: r1, (k2, v2) :: r2 => (k1 == k2) && (v1 == v2) && vecEq r1 r2
  | _, _ => false
def vecMerge (u v : VecZI) : VecZI :=
  u.foldl (fun acc (k, val) => vecAddMode acc k val) v
def vecIP (u v : VecZI) : ZI :=
  u.foldl (fun s (k, uk) => zadd s (z3ip uk (vecGet v k))) (0, 0)
def vecRealNorm2 (u : VecZI) : Int := (vecIP u u).1
def checkVecBasic (sMax : Int) (v : VecZI) : Bool :=
  (!v.isEmpty) && checkSortedStrict v &&
  v.all (fun (k, uk) =>
    let n2 := normSqZ3 k
    decide (0 < n2) && decide (n2 ≤ sMax) &&
    (zdot k uk == (0, 0)) && (vecGet v (z3neg k) == z3conj uk))
def checkVecShell (s : Int) (v : VecZI) : Bool :=
  v.all (fun (k, _) => normSqZ3 k == s)
def rScaleZI (r : Int) (z : ZI) : ZI :=
  if r == 0 then (0, 0) else if r == 1 then z else (-z.1, -z.2)
def applyRVFast (g : SymG) (u : Z3I) : Z3I :=
  (zadd (zadd (rScaleZI g.1.1 u.1) (rScaleZI g.1.2.1 u.2.1)) (rScaleZI g.1.2.2 u.2.2),
   zadd (zadd (rScaleZI g.2.1.1 u.1) (rScaleZI g.2.1.2.1 u.2.1)) (rScaleZI g.2.1.2.2 u.2.2),
   zadd (zadd (rScaleZI g.2.2.1.1 u.1) (rScaleZI g.2.2.1.2.1 u.2.1)) (rScaleZI g.2.2.1.2.2 u.2.2))
def phMulZI (ph z : ZI) : ZI :=
  if ph == (1, 0) then z else if ph == (-1, 0) then (-z.1, -z.2)
  else if ph == (0, 1) then (-z.2, z.1) else (z.2, -z.1)
def phaseZIFast (m : Int) : ZI :=
  match (m + 64).toNat % 4 with
  | 0 => (1, 0) | 1 => (0, 1) | 2 => (-1, 0) | _ => (0, -1)
def applyGGAtK (g ginv : SymG) (v : VecZI) (k : Z3) : Z3I :=
  let vprev := vecGet v (applyR ginv k)
  if z3isZero vprev then z3zero else
  let ph := phaseZIFast (-(k.x * g.2.2.2.1 + k.y * g.2.2.2.2.1 + k.z * g.2.2.2.2.2))
  let rv := applyRVFast g vprev
  (phMulZI ph rv.1, phMulZI ph rv.2.1, phMulZI ph rv.2.2)
def checkGenCharEq (gi1 gi2 : Nat) (s1 s2 : Int) (w : List Int) : Bool :=
  -- Check character table on groupO_ABC matches w/6 generated by (gi1->s1, gi2->s2)!
  let g1 := groupO_ABC.getD gi1 ((0,0,0),(0,0,0),(0,0,0),(0,0,0))
  let g2 := groupO_ABC.getD gi2 ((0,0,0),(0,0,0),(0,0,0),(0,0,0))
  (w.getD 3 0 == 6) && (w.getD gi1 0 == 6 * s1) && (w.getD gi2 0 == 6 * s2) &&
  (List.range 24).all (fun i =>
    let gi := groupO_ABC.getD i ((0,0,0),(0,0,0),(0,0,0),(0,0,0))
    let wi := w.getD i 0
    (wi == 6 || wi == -6) &&
    (let j1 := (List.range 24).find? (fun j => groupO_ABC.getD j ((0,0,0),(0,0,0),(0,0,0),(0,0,0)) == gMul g1 gi)
     let j2 := (List.range 24).find? (fun j => groupO_ABC.getD j ((0,0,0),(0,0,0),(0,0,0),(0,0,0)) == gMul g2 gi)
     match j1, j2 with | some a, some b => (w.getD a 0 == s1 * wi) && (w.getD b 0 == s2 * wi) | _, _ => false))
def checkGenScaled (g ginv : SymG) (s : Int) (v : VecZI) : Bool :=
  v.all (fun (k, _) => !(z3isZero (vecGet v (applyR g k)))) &&
  v.all (fun (k, vk) => applyGGAtK g ginv v k == z3scale s vk)
def checkGenESum (g4 g4i g16 g16i : SymG) (v : VecZI) : Bool :=
  let chk := fun k =>
    let s := z3add (z3add (vecGet v k) (applyGGAtK g4 g4i v k)) (applyGGAtK g16 g16i v k)
    z3isZero s
  v.all (fun (k, _) => chk k && chk (applyR g4 k) && chk (applyR g16 k))
def checkSubG2 (g1 g2 : SymG) (ids : List Nat) (w : List Int) (s1 s2 : Int) : Bool :=
  let sub := ids.map (fun i => groupO_ABC.getD i ((0,0,0),(0,0,0),(0,0,0),(0,0,0)))
  let cls := sub.all (fun a => sub.contains (gMul g1 a) && sub.contains (gMul g2 a))
  let mulOk := ids.all (fun i =>
    let a := groupO_ABC.getD i ((0,0,0),(0,0,0),(0,0,0),(0,0,0))
    match (List.range 24).find? (fun j => groupO_ABC.getD j ((0,0,0),(0,0,0),(0,0,0),(0,0,0)) == gMul g1 a),
          (List.range 24).find? (fun j => groupO_ABC.getD j ((0,0,0),(0,0,0),(0,0,0),(0,0,0)) == gMul g2 a) with
    | some a1, some a2 => (w.getD a1 0 == s1 * w.getD i 0) && (w.getD a2 0 == s2 * w.getD i 0)
    | _, _ => false)
  cls && mulOk
def checkK8Char (ids : List Nat) (w : List Int) (g1 g2 g4 : Nat) (s1 s2 s4 : Int) : Bool :=
  let c1 := groupO_ABC.getD g1 ((0,0,0),(0,0,0),(0,0,0),(0,0,0))
  let c2 := groupO_ABC.getD g2 ((0,0,0),(0,0,0),(0,0,0),(0,0,0))
  let c4 := groupO_ABC.getD g4 ((0,0,0),(0,0,0),(0,0,0),(0,0,0))
  (w.getD 3 0 == 6) &&
  ((List.range 24).all (fun i => (w.getD i 0 == 0) == !(ids.contains i))) &&
  ids.all (fun i =>
    let a := groupO_ABC.getD i ((0,0,0),(0,0,0),(0,0,0),(0,0,0))
    (w.getD i 0 == 6 || w.getD i 0 == -6) &&
    match (List.range 24).find? (fun j => groupO_ABC.getD j ((0,0,0),(0,0,0),(0,0,0),(0,0,0)) == gMul c1 a),
          (List.range 24).find? (fun j => groupO_ABC.getD j ((0,0,0),(0,0,0),(0,0,0),(0,0,0)) == gMul c2 a),
          (List.range 24).find? (fun j => groupO_ABC.getD j ((0,0,0),(0,0,0),(0,0,0),(0,0,0)) == gMul c4 a) with
    | some a1, some a2, some a4 =>
      (w.getD a1 0 == s1 * w.getD i 0) && (w.getD a2 0 == s2 * w.getD i 0) && (w.getD a4 0 == s4 * w.getD i 0)
    | _, _, _ => false)
def checkBasisOrtho (shells : List Int) (n2s : List Int) (bs : List VecZI) : Bool :=
  let n := bs.length
  (shells.length == n) && (n2s.length == n) &&
  (List.range n).all (fun i =>
    let vi := bs.getD i []
    let si := shells.getD i 0
    checkVecShell si vi &&
    decide (0 < n2s.getD i 0) &&
    (List.range n).all (fun j =>
      if j < i then true else
      if i == j then vecIP vi vi == (n2s.getD i 0, 0)
      else if shells.getD j 0 != si then true
      else vecIP vi (bs.getD j []) == (0, 0)))

def negIMul (z : ZI) : ZI := (z.2, -z.1)
def unitMulZI (a b : ZI) : ZI :=
  if a == (0, 0) then (0, 0) else if a == (1, 0) then b
  else if a == (0, 1) then (-b.2, b.1) else (b.2, -b.1)
def evalFourNegSAt (v : VecZI) (k : Z3) : Z3I :=
  if k == ⟨0, 0, 0⟩ then z3zero else
  twoUAbcModes.foldl (fun acc (l, twoUl) =>
    let p : Z3 := ⟨k.x - l.x, k.y - l.y, k.z - l.z⟩
    let vp := vecGet v p
    if z3isZero vp then acc else
    let d_lp := zadd (zadd (rScaleZI l.x vp.1) (rScaleZI l.y vp.2.1)) (rScaleZI l.z vp.2.2)
    let d_up := zadd (zadd (unitMulZI twoUl.1 vp.1) (unitMulZI twoUl.2.1 vp.2.1)) (unitMulZI twoUl.2.2 vp.2.2)
    let s0 := zadd (unitMulZI twoUl.1 d_lp) (rScaleZI l.x d_up)
    let s1 := zadd (unitMulZI twoUl.2.1 d_lp) (rScaleZI l.y d_up)
    let s2 := zadd (unitMulZI twoUl.2.2 d_lp) (rScaleZI l.z d_up)
    z3add acc (negIMul s0, negIMul s1, negIMul s2)) z3zero
/-- Zero-allocation exact check: 4*(-S_ABC)(v) == w everywhere on Z^3 \ {0}. -/
def checkFourNegSMatch (v w : VecZI) : Bool :=
  checkSortedStrict w &&
  w.all (fun (k, wk) => (!z3isZero wk) && (evalFourNegSAt v k == wk)) &&
  v.all (fun (p, _) => twoUAbcModes.all (fun (l, _) =>
    let k := kadd p l
    if k == ⟨0, 0, 0⟩ then true else evalFourNegSAt v k == vecGet w k))

-- Exact integer-scaled Leray projection on shell |k|^2 = st: P_tilde_st(z) = st * z - (k . z) * k
def projShellScaled (st : Int) (w : VecZI) : VecZI :=
  w.foldr (fun (k, wk) acc =>
    if normSqZ3 k != st then acc else
    let d := zdot k wk
    let p0 := zsub (zscale st wk.1) (zmul d (k.x, 0))
    let p1 := zsub (zscale st wk.2.1) (zmul d (k.y, 0))
    let p2 := zsub (zscale st wk.2.2) (zmul d (k.z, 0))
    if z3isZero (p0, p1, p2) then acc else (k, (p0, p1, p2)) :: acc) []

def countK5Slice (x y : Int) : Nat :=
  let r := [-2, -1, 0, 1, 2]
  (r.filter (fun z => let n2 := x*x + y*y + z*z; decide (0 < n2) && decide (n2 ≤ 5))).length
def checkK5Completeness : Bool :=
  let r := [-2, -1, 0, 1, 2]
  (r.foldl (fun s x => s + r.foldl (fun s2 y => s2 + countK5Slice x y) 0) 0) == 56

theorem abc_k5_mode_completeness : checkK5Completeness = true ∧ 1*3 + 1*5 + 2*10 + 3*15 + 3*13 = 2 * 56 := by
  exact ⟨by decide, by decide⟩

-- Exact Schur verification from kernel-verified ws, verified pwsList, and verified alcmQ!
def checkSchurFromWs (sMax : Int) (tailShells : List Int) (bs ws : List VecZI)
    (pwsList : List (List VecZI)) (D_list : List Int) (S4_mat : List (List Int))
    (G16_list : List (List (List Int))) (lhsC rhsC : Int) (qVec : List Int)
    (A_lcm nN nD b0 : Int) (cList alcmQ : List Int) (M_int : List (List Int)) : Bool :=
  let r := bs.length
  let shellsOk := (ws.length == r) && ws.all (fun w => checkSortedStrict w && w.all (fun (k, _) =>
    let n2 := normSqZ3 k; decide (n2 ≤ sMax) || tailShells.contains n2))
  let wOk := (alcmQ.length == tailShells.length) && (cList.length == tailShells.length) &&
    (List.range tailShells.length).all (fun ti =>
      decide (0 < cList.getD ti 0) && (alcmQ.getD ti 0 * cList.getD ti 0 == A_lcm))
  let pOk := (pwsList.length == tailShells.length) &&
    (List.range tailShells.length).all (fun ti =>
      let st := tailShells.getD ti 0
      let pws := pwsList.getD ti []
      (pws.length == r) && (List.range r).all (fun i =>
        vecEq (projShellScaled st (ws.getD i [])) (pws.getD i [])))
  let sOk := (List.range r).all (fun i => (List.range r).all (fun j =>
    if j < i then (S4_mat.getD i []).getD j 0 == (S4_mat.getD j []).getD i 0
    else vecIP (bs.getD i []) (ws.getD j []) == ((S4_mat.getD i []).getD j 0, 0)))
  let tOk := (List.range tailShells.length).all (fun ti =>
    let Gt := G16_list.getD ti []
    let pws := pwsList.getD ti []
    (List.range r).all (fun i => (List.range r).all (fun j =>
      if j < i then (Gt.getD i []).getD j 0 == (Gt.getD j []).getD i 0
      else vecIP (pws.getD i []) (pws.getD j []) == ((Gt.getD i []).getD j 0, 0))))
  let mOk := (List.range r).all (fun i => (List.range r).all (fun j =>
    let di := if i == j then D_list.getD i 0 else 0
    let br0 := A_lcm * (4 * nN * di - nD * (S4_mat.getD i []).getD j 0)
    let br := (List.range tailShells.length).foldl (fun acc ti =>
      acc - alcmQ.getD ti 0 * nD * b0 * ((G16_list.getD ti []).getD i []).getD j 0) br0
    lhsC * (M_int.getD i []).getD j 0 == rhsC * qVec.getD i 0 * qVec.getD j 0 * br))
  shellsOk && wOk && pOk && sOk && tOk && mOk

def absZ (a : Int) : Int := if decide (0 ≤ a) then a else -a
def matGetZ (M : List (List Int)) (i j : Nat) : Int := (M.getD i []).getD j 0
def ldltEntryZ (n : Nat) (L : List (List Int)) (d : List Int) (i j : Nat) : Int :=
  (List.range n).foldl (fun s k => s + matGetZ L i k * d.getD k 0 * matGetZ L j k) 0
def resEntryZ (sM sL : Int) (n : Nat) (M L : List (List Int)) (d : List Int) (i j : Nat) : Int :=
  sL * matGetZ M i j - sM * ldltEntryZ n L d i j
def checkIntSOS (n : Nat) (sM sL : Int) (M L : List (List Int)) (d : List Int) : Bool :=
  let sPos := decide (0 < sM) && decide (0 < sL)
  let dPos := d.length == n && d.all (fun x => decide (0 < x))
  let rSym := (List.range n).all fun i => (List.range n).all fun j =>
    resEntryZ sM sL n M L d i j == resEntryZ sM sL n M L d j i
  let dom := (List.range n).all fun i =>
    let rii := resEntryZ sM sL n M L d i i
    let off := (List.range n).foldl (fun s j =>
      if i = j then s else s + absZ (resEntryZ sM sL n M L d i j)) 0
    decide (off ≤ rii)
  sPos && dPos && rSym && dom

def sumListZ (l : List Nat) (f : Nat → Int) : Int := l.foldl (fun s k => s + f k) 0
def sumRangeZ (n : Nat) (f : Nat → Int) : Int := sumListZ (List.range n) f
def quadFormZ (n : Nat) (A : Nat → Nat → Int) (x : Nat → Int) : Int :=
  sumRangeZ n (fun i => sumRangeZ n (fun j => x i * A i j * x j))

private theorem sq_nn_int (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -a := by omega
    have hp : 0 ≤ (-a) * (-a) := Int.mul_nonneg hn hn
    have he : (-a) * (-a) = a * a := by grind
    omega
private theorem sumListZ_shift (l : List Nat) (f : Nat → Int) (acc : Int) :
    l.foldl (fun s k => s + f k) acc = acc + sumListZ l f := by
  induction l generalizing acc with
  | nil => simp [sumListZ]
  | cons hd tl ih => simp only [sumListZ, List.foldl_cons] at ih ⊢; rw [ih (acc + f hd), ih (0 + f hd)]; omega
private theorem sumListZ_cons (hd : Nat) (tl : List Nat) (f : Nat → Int) :
    sumListZ (hd :: tl) f = f hd + sumListZ tl f := by
  unfold sumListZ; simp only [List.foldl_cons]; rw [sumListZ_shift]; unfold sumListZ; omega
private theorem sumListZ_nn (l : List Nat) (f : Nat → Int) (hf : ∀ k ∈ l, 0 ≤ f k) : 0 ≤ sumListZ l f := by
  induction l with
  | nil => simp [sumListZ]
  | cons hd tl ih => rw [sumListZ_cons]; have := hf hd (by simp); have := ih (fun k hk => hf k (by simp [hk])); omega
private theorem sumListZ_zero (l : List Nat) : sumListZ l (fun _ => 0) = 0 := by
  induction l with | nil => rfl | cons _ _ ih => rw [sumListZ_cons, ih]; omega
private theorem sumListZ_add (l : List Nat) (f g : Nat → Int) :
    sumListZ l (fun k => f k + g k) = sumListZ l f + sumListZ l g := by
  induction l with | nil => simp [sumListZ] | cons _ _ ih => rw [sumListZ_cons, sumListZ_cons, sumListZ_cons, ih]; omega
private theorem sumListZ_sub (l : List Nat) (f g : Nat → Int) :
    sumListZ l (fun k => f k - g k) = sumListZ l f - sumListZ l g := by
  induction l with | nil => simp [sumListZ] | cons _ _ ih => rw [sumListZ_cons, sumListZ_cons, sumListZ_cons, ih]; omega
private theorem sumListZ_congr (l : List Nat) (f g : Nat → Int) (h : ∀ k ∈ l, f k = g k) : sumListZ l f = sumListZ l g := by
  induction l with | nil => rfl | cons hd _ ih => rw [sumListZ_cons, sumListZ_cons, h hd (by simp), ih (fun k hk => h k (by simp [hk]))]
private theorem sumListZ_mul_left (l : List Nat) (c : Int) (f : Nat → Int) :
    c * sumListZ l f = sumListZ l (fun k => c * f k) := by
  induction l with | nil => simp [sumListZ] | cons _ _ ih => rw [sumListZ_cons, sumListZ_cons, Int.mul_add, ih]
private theorem sumListZ_mul_right (l : List Nat) (f : Nat → Int) (c : Int) :
    sumListZ l f * c = sumListZ l (fun k => f k * c) := by
  rw [Int.mul_comm, sumListZ_mul_left]; apply sumListZ_congr; intro k _; exact Int.mul_comm c (f k)
private theorem sumListZ_swap (l1 l2 : List Nat) (F : Nat → Nat → Int) :
    sumListZ l1 (fun i => sumListZ l2 (fun j => F i j)) = sumListZ l2 (fun j => sumListZ l1 (fun i => F i j)) := by
  induction l1 with
  | nil => change 0 = sumListZ l2 (fun _ => 0); exact (sumListZ_zero l2).symm
  | cons a _ iha => rw [sumListZ_cons, iha, ← sumListZ_add]; apply sumListZ_congr; intro j _; rw [sumListZ_cons]
private theorem sumRangeZ_indicator (n i : Nat) (v : Int) (hi : i < n) :
    sumRangeZ n (fun j => if i = j then v else 0) = v := by
  have aux : ∀ (l : List Nat), l.Nodup → sumListZ l (fun j => if i = j then v else 0) = if i ∈ l then v else 0 := by
    intro l hnd; induction l with
    | nil => simp [sumListZ]
    | cons hd tl ih =>
      have ⟨hnot, htl⟩ := List.nodup_cons.mp hnd; rw [sumListZ_cons, ih htl]
      by_cases hhd : i = hd
      · subst hhd; simp [hnot]
      · simp [hhd]
  have h := aux (List.range n) List.nodup_range; simp only [sumRangeZ, List.mem_range, hi, ↓reduceIte] at h ⊢; exact h
private theorem off_pair_nn_int (c x y : Int) : 0 ≤ absZ c * (x * x + y * y) + 2 * c * x * y := by
  unfold absZ; by_cases hc : 0 ≤ c
  · have hb : decide (0 ≤ c) = true := decide_eq_true hc; simp only [hb, ↓reduceIte]
    have := Int.mul_nonneg hc (sq_nn_int (x + y))
    have : c * ((x + y) * (x + y)) = c * (x * x + y * y) + 2 * c * x * y := by grind
    omega
  · have hb : decide (0 ≤ c) = false := decide_eq_false hc; simp only [hb, Bool.false_eq_true, ↓reduceIte]
    have := Int.mul_nonneg (by omega : 0 ≤ -c) (sq_nn_int (x - y))
    have : (-c) * ((x - y) * (x - y)) = (-c) * (x * x + y * y) + 2 * c * x * y := by grind
    omega
private theorem foldl_if_eq_sumListZ (l : List Nat) (i : Nat) (g : Nat → Int) :
    l.foldl (fun s j => if i = j then s else s + g j) 0 = sumListZ l (fun j => if i = j then 0 else g j) := by
  unfold sumListZ
  have aux : ∀ acc, l.foldl (fun s j => if i = j then s else s + g j) acc = l.foldl (fun s j => s + if i = j then 0 else g j) acc := by
    induction l with
    | nil => intro _; rfl
    | cons hd tl ih =>
      intro acc; simp only [List.foldl_cons]; by_cases heq : i = hd
      · have h1 : (if i = hd then acc else acc + g hd) = acc := by simp [heq]
        have h2 : (if i = hd then 0 else g hd) = 0 := by simp [heq]
        rw [h1, h2, Int.add_zero]; exact ih acc
      · have h1 : (if i = hd then acc else acc + g hd) = acc + g hd := by simp [heq]
        have h2 : (if i = hd then 0 else g hd) = g hd := by simp [heq]
        rw [h1, h2]; exact ih (acc + g hd)
  exact aux 0
private theorem getD_mem_of_lt : ∀ (d : List Int) (k : Nat), k < d.length → d.getD k 0 ∈ d
  | [], _, hk => absurd hk (by simp)
  | _ :: _, 0, _ => by simp [List.getD]
  | _ :: as, k + 1, hk => by simp only [List.getD_cons_succ]; exact List.mem_cons_of_mem _ (getD_mem_of_lt as k (by simp at hk; omega))
theorem diag_dom_quad_nn (n : Nat) (R : Nat → Nat → Int) (x : Nat → Int)
    (hsym : ∀ i j, i < n → j < n → R i j = R j i)
    (hdom : ∀ i, i < n → sumRangeZ n (fun j => if i = j then 0 else absZ (R i j)) ≤ R i i) : 0 ≤ quadFormZ n R x := by
  let off i j : Int := if i = j then 0 else absZ (R i j)
  have h1 : 0 ≤ sumRangeZ n (fun i => (R i i - sumRangeZ n (off i)) * (x i * x i)) := by
    apply sumListZ_nn; intro i hi; exact Int.mul_nonneg (Int.sub_nonneg.mpr (hdom i (List.mem_range.mp hi))) (sq_nn_int (x i))
  have h2 : 0 ≤ sumRangeZ n (fun i => sumRangeZ n (fun j => off i j * (x i * x i + x j * x j) + 2 * (if i = j then 0 else R i j) * x i * x j)) := by
    apply sumListZ_nn; intro i _; apply sumListZ_nn; intro j _; by_cases hij : i = j
    · simp [off, hij]
    · simp only [off, hij, ↓reduceIte]; exact off_pair_nn_int (R i j) (x i) (x j)
  have hsym_eq : sumRangeZ n (fun i => sumRangeZ n (fun j => off i j * (x j * x j))) = sumRangeZ n (fun i => sumRangeZ n (fun j => off i j * (x i * x i))) := by
    unfold sumRangeZ; rw [sumListZ_swap]; apply sumListZ_congr; intro j hj; apply sumListZ_congr; intro i hi
    have hij := hsym i j (List.mem_range.mp hi) (List.mem_range.mp hj); by_cases heq : i = j
    · simp [off, heq]
    · simp [off, heq, Ne.symm heq, hij]
  have hsum2 : sumRangeZ n (fun i => sumRangeZ n (fun j => off i j * (x i * x i + x j * x j) + 2 * (if i = j then 0 else R i j) * x i * x j)) =
      2 * sumRangeZ n (fun i => sumRangeZ n (off i) * (x i * x i)) + 2 * sumRangeZ n (fun i => sumRangeZ n (fun j => x i * (if i = j then 0 else R i j) * x j)) := by
    unfold sumRangeZ at hsym_eq ⊢
    have step1 : sumListZ (List.range n) (fun i => sumListZ (List.range n) (fun j => off i j * (x i * x i + x j * x j) + 2 * (if i = j then 0 else R i j) * x i * x j)) =
        sumListZ (List.range n) (fun i => (sumListZ (List.range n) (fun j => off i j * (x i * x i)) + sumListZ (List.range n) (fun j => off i j * (x j * x j))) + 2 * sumListZ (List.range n) (fun j => x i * (if i = j then 0 else R i j) * x j)) := by
      apply sumListZ_congr; intro i _; rw [← sumListZ_add, sumListZ_mul_left, ← sumListZ_add]; apply sumListZ_congr; intro j _; grind
    rw [step1, sumListZ_add, sumListZ_add, ← sumListZ_mul_left, hsym_eq]
    have hmr : sumListZ (List.range n) (fun i => sumListZ (List.range n) (fun j => off i j * (x i * x i))) = sumListZ (List.range n) (fun i => sumListZ (List.range n) (off i) * (x i * x i)) := by
      apply sumListZ_congr; intro i _; exact (sumListZ_mul_right _ _ _).symm
    rw [hmr]; omega
  have hqsplit : quadFormZ n R x = sumRangeZ n (fun i => R i i * (x i * x i)) + sumRangeZ n (fun i => sumRangeZ n (fun j => x i * (if i = j then 0 else R i j) * x j)) := by
    unfold quadFormZ sumRangeZ; rw [← sumListZ_add]; apply sumListZ_congr; intro i hi
    have hin : sumListZ (List.range n) (fun j => x i * R i j * x j) = sumListZ (List.range n) (fun j => if i = j then x i * R i i * x i else 0) + sumListZ (List.range n) (fun j => x i * (if i = j then 0 else R i j) * x j) := by
      rw [← sumListZ_add]; apply sumListZ_congr; intro j _; by_cases heq : i = j <;> simp [heq]
    have hind := sumRangeZ_indicator n i (x i * R i i * x i) (List.mem_range.mp hi); unfold sumRangeZ at hind
    rw [hin, hind]; grind
  have h1_sub : sumRangeZ n (fun i => (R i i - sumRangeZ n (off i)) * (x i * x i)) = sumRangeZ n (fun i => R i i * (x i * x i)) - sumRangeZ n (fun i => sumRangeZ n (off i) * (x i * x i)) := by
    unfold sumRangeZ; rw [← sumListZ_sub]; apply sumListZ_congr; intro i _; grind
  omega
theorem ldlt_quad_nn (n : Nat) (L : List (List Int)) (d : List Int) (x : Nat → Int) (hd : ∀ k, k < n → 0 ≤ d.getD k 0) : 0 ≤ quadFormZ n (fun i j => ldltEntryZ n L d i j) x := by
  have heq : quadFormZ n (fun i j => ldltEntryZ n L d i j) x = sumRangeZ n (fun k => d.getD k 0 * (sumRangeZ n (fun i => matGetZ L i k * x i) * sumRangeZ n (fun j => matGetZ L j k * x j))) := by
    unfold quadFormZ ldltEntryZ sumRangeZ
    have h1 : sumListZ (List.range n) (fun i => sumListZ (List.range n) (fun j => x i * sumListZ (List.range n) (fun k => matGetZ L i k * d.getD k 0 * matGetZ L j k) * x j)) =
        sumListZ (List.range n) (fun i => sumListZ (List.range n) (fun k => sumListZ (List.range n) (fun j => x i * (matGetZ L i k * d.getD k 0 * matGetZ L j k) * x j))) := by
      apply sumListZ_congr; intro i _; rw [← sumListZ_swap]; apply sumListZ_congr; intro j _; rw [sumListZ_mul_left, sumListZ_mul_right]
    change sumListZ (List.range n) (fun i => sumListZ (List.range n) (fun j => x i * sumListZ (List.range n) (fun k => matGetZ L i k * d.getD k 0 * matGetZ L j k) * x j)) = _
    rw [h1, sumListZ_swap]; apply sumListZ_congr; intro k _; rw [sumListZ_mul_left, sumListZ_mul_left]; apply sumListZ_congr; intro i _; rw [sumListZ_mul_right, sumListZ_mul_left]; apply sumListZ_congr; intro j _; grind
  rw [heq]; apply sumListZ_nn; intro k hk; exact Int.mul_nonneg (hd k (List.mem_range.mp hk)) (sq_nn_int _)
theorem checkIntSOS_sound (n : Nat) (sM sL : Int) (M L : List (List Int)) (d : List Int) (x : Nat → Int) (h : checkIntSOS n sM sL M L d = true) : 0 ≤ quadFormZ n (matGetZ M) x := by
  unfold checkIntSOS at h; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨hsM, hsL⟩, ⟨hdlen, hdpos⟩⟩, hsym⟩, hdom⟩ := h
  have hR : 0 ≤ quadFormZ n (resEntryZ sM sL n M L d) x := by
    apply diag_dom_quad_nn n _ x (fun i j hi hj => hsym i hi j hj) (fun i hi => by have := hdom i hi; rw [foldl_if_eq_sumListZ] at this; exact this)
  have hL : 0 ≤ quadFormZ n (fun i j => ldltEntryZ n L d i j) x := by
    apply ldlt_quad_nn n L d x (fun k hk => Int.le_of_lt (hdpos _ (getD_mem_of_lt d k (hdlen ▸ hk))))
  have hcomb : sL * quadFormZ n (matGetZ M) x = quadFormZ n (resEntryZ sM sL n M L d) x + sM * quadFormZ n (fun i j => ldltEntryZ n L d i j) x := by
    unfold quadFormZ resEntryZ sumRangeZ; rw [sumListZ_mul_left, sumListZ_mul_left, ← sumListZ_add]; apply sumListZ_congr; intro i _; rw [sumListZ_mul_left, sumListZ_mul_left, ← sumListZ_add]; apply sumListZ_congr; intro j _; grind
  have hmul_nn : 0 ≤ sL * quadFormZ n (matGetZ M) x := by rw [hcomb]; exact Int.add_nonneg hR (Int.mul_nonneg (Int.le_of_lt hsM) hL)
  by_cases hq : 0 ≤ quadFormZ n (matGetZ M) x
  · exact hq
  · have hneg : quadFormZ n (matGetZ M) x ≤ -1 := by omega
    have hbad : sL * quadFormZ n (matGetZ M) x ≤ -sL := by have := Int.mul_le_mul_of_nonneg_left hneg (Int.le_of_lt hsL); grind
    omega


def a2_10_bs : List VecZI := [
  [(⟨-1, 0, 0⟩, ((0, 0), (0, -1), (1, 0))), (⟨0, -1, 0⟩, ((1, 0), (0, 0), (0, -1))), (⟨0, 0, -1⟩, ((0, -1), (1, 0), (0, 0))), (⟨0, 0, 1⟩, ((0, 1), (1, 0), (0, 0))), (⟨0, 1, 0⟩, ((1, 0), (0, 0), (0, 1))), (⟨1, 0, 0⟩, ((0, 0), (0, 1), (1, 0)))],
  [(⟨-1, -1, 0⟩, ((1, 0), (-1, 0), (0, 0))), (⟨-1, 0, -1⟩, ((-1, 0), (0, 0), (1, 0))), (⟨-1, 0, 1⟩, ((-1, 0), (0, 0), (-1, 0))), (⟨-1, 1, 0⟩, ((-1, 0), (-1, 0), (0, 0))), (⟨0, -1, -1⟩, ((0, 0), (1, 0), (-1, 0))), (⟨0, -1, 1⟩, ((0, 0), (-1, 0), (-1, 0))), (⟨0, 1, -1⟩, ((0, 0), (-1, 0), (-1, 0))), (⟨0, 1, 1⟩, ((0, 0), (1, 0), (-1, 0))), (⟨1, -1, 0⟩, ((-1, 0), (-1, 0), (0, 0))), (⟨1, 0, -1⟩, ((-1, 0), (0, 0), (-1, 0))), (⟨1, 0, 1⟩, ((-1, 0), (0, 0), (1, 0))), (⟨1, 1, 0⟩, ((1, 0), (-1, 0), (0, 0)))],
  [(⟨-1, -1, 0⟩, ((0, 0), (0, 0), (0, 1))), (⟨-1, 0, -1⟩, ((0, 0), (0, 1), (0, 0))), (⟨-1, 0, 1⟩, ((0, 0), (0, -1), (0, 0))), (⟨-1, 1, 0⟩, ((0, 0), (0, 0), (0, 1))), (⟨0, -1, -1⟩, ((0, 1), (0, 0), (0, 0))), (⟨0, -1, 1⟩, ((0, 1), (0, 0), (0, 0))), (⟨0, 1, -1⟩, ((0, -1), (0, 0), (0, 0))), (⟨0, 1, 1⟩, ((0, -1), (0, 0), (0, 0))), (⟨1, -1, 0⟩, ((0, 0), (0, 0), (0, -1))), (⟨1, 0, -1⟩, ((0, 0), (0, 1), (0, 0))), (⟨1, 0, 1⟩, ((0, 0), (0, -1), (0, 0))), (⟨1, 1, 0⟩, ((0, 0), (0, 0), (0, -1)))],
  [(⟨-2, -1, 0⟩, ((1, 0), (-2, 0), (0, 0))), (⟨-2, 0, -1⟩, ((0, 1), (0, 0), (0, -2))), (⟨-2, 0, 1⟩, ((0, -1), (0, 0), (0, -2))), (⟨-2, 1, 0⟩, ((1, 0), (2, 0), (0, 0))), (⟨-1, -2, 0⟩, ((0, -2), (0, 1), (0, 0))), (⟨-1, 0, -2⟩, ((-2, 0), (0, 0), (1, 0))), (⟨-1, 0, 2⟩, ((2, 0), (0, 0), (1, 0))), (⟨-1, 2, 0⟩, ((0, 2), (0, 1), (0, 0))), (⟨0, -2, -1⟩, ((0, 0), (1, 0), (-2, 0))), (⟨0, -2, 1⟩, ((0, 0), (1, 0), (2, 0))), (⟨0, -1, -2⟩, ((0, 0), (0, -2), (0, 1))), (⟨0, -1, 2⟩, ((0, 0), (0, 2), (0, 1))), (⟨0, 1, -2⟩, ((0, 0), (0, -2), (0, -1))), (⟨0, 1, 2⟩, ((0, 0), (0, 2), (0, -1))), (⟨0, 2, -1⟩, ((0, 0), (1, 0), (2, 0))), (⟨0, 2, 1⟩, ((0, 0), (1, 0), (-2, 0))), (⟨1, -2, 0⟩, ((0, -2), (0, -1), (0, 0))), (⟨1, 0, -2⟩, ((2, 0), (0, 0), (1, 0))), (⟨1, 0, 2⟩, ((-2, 0), (0, 0), (1, 0))), (⟨1, 2, 0⟩, ((0, 2), (0, -1), (0, 0))), (⟨2, -1, 0⟩, ((1, 0), (2, 0), (0, 0))), (⟨2, 0, -1⟩, ((0, 1), (0, 0), (0, 2))), (⟨2, 0, 1⟩, ((0, -1), (0, 0), (0, 2))), (⟨2, 1, 0⟩, ((1, 0), (-2, 0), (0, 0)))],
  [(⟨-2, -1, 0⟩, ((0, 0), (0, 0), (0, 1))), (⟨-2, 0, -1⟩, ((0, 0), (1, 0), (0, 0))), (⟨-2, 0, 1⟩, ((0, 0), (1, 0), (0, 0))), (⟨-2, 1, 0⟩, ((0, 0), (0, 0), (0, -1))), (⟨-1, -2, 0⟩, ((0, 0), (0, 0), (1, 0))), (⟨-1, 0, -2⟩, ((0, 0), (0, 1), (0, 0))), (⟨-1, 0, 2⟩, ((0, 0), (0, 1), (0, 0))), (⟨-1, 2, 0⟩, ((0, 0), (0, 0), (1, 0))), (⟨0, -2, -1⟩, ((0, 1), (0, 0), (0, 0))), (⟨0, -2, 1⟩, ((0, -1), (0, 0), (0, 0))), (⟨0, -1, -2⟩, ((1, 0), (0, 0), (0, 0))), (⟨0, -1, 2⟩, ((1, 0), (0, 0), (0, 0))), (⟨0, 1, -2⟩, ((1, 0), (0, 0), (0, 0))), (⟨0, 1, 2⟩, ((1, 0), (0, 0), (0, 0))), (⟨0, 2, -1⟩, ((0, 1), (0, 0), (0, 0))), (⟨0, 2, 1⟩, ((0, -1), (0, 0), (0, 0))), (⟨1, -2, 0⟩, ((0, 0), (0, 0), (1, 0))), (⟨1, 0, -2⟩, ((0, 0), (0, -1), (0, 0))), (⟨1, 0, 2⟩, ((0, 0), (0, -1), (0, 0))), (⟨1, 2, 0⟩, ((0, 0), (0, 0), (1, 0))), (⟨2, -1, 0⟩, ((0, 0), (0, 0), (0, 1))), (⟨2, 0, -1⟩, ((0, 0), (1, 0), (0, 0))), (⟨2, 0, 1⟩, ((0, 0), (1, 0), (0, 0))), (⟨2, 1, 0⟩, ((0, 0), (0, 0), (0, -1)))],
  [(⟨-2, -1, -1⟩, ((1, 0), (-1, 0), (-1, 0))), (⟨-2, -1, 1⟩, ((-1, 0), (1, 0), (-1, 0))), (⟨-2, 1, -1⟩, ((1, 0), (1, 0), (-1, 0))), (⟨-2, 1, 1⟩, ((-1, 0), (-1, 0), (-1, 0))), (⟨-1, -2, -1⟩, ((-1, 0), (1, 0), (-1, 0))), (⟨-1, -2, 1⟩, ((-1, 0), (1, 0), (1, 0))), (⟨-1, -1, -2⟩, ((-1, 0), (-1, 0), (1, 0))), (⟨-1, -1, 2⟩, ((-1, 0), (-1, 0), (-1, 0))), (⟨-1, 1, -2⟩, ((1, 0), (-1, 0), (-1, 0))), (⟨-1, 1, 2⟩, ((1, 0), (-1, 0), (1, 0))), (⟨-1, 2, -1⟩, ((-1, 0), (-1, 0), (-1, 0))), (⟨-1, 2, 1⟩, ((-1, 0), (-1, 0), (1, 0))), (⟨1, -2, -1⟩, ((-1, 0), (-1, 0), (1, 0))), (⟨1, -2, 1⟩, ((-1, 0), (-1, 0), (-1, 0))), (⟨1, -1, -2⟩, ((1, 0), (-1, 0), (1, 0))), (⟨1, -1, 2⟩, ((1, 0), (-1, 0), (-1, 0))), (⟨1, 1, -2⟩, ((-1, 0), (-1, 0), (-1, 0))), (⟨1, 1, 2⟩, ((-1, 0), (-1, 0), (1, 0))), (⟨1, 2, -1⟩, ((-1, 0), (1, 0), (1, 0))), (⟨1, 2, 1⟩, ((-1, 0), (1, 0), (-1, 0))), (⟨2, -1, -1⟩, ((-1, 0), (-1, 0), (-1, 0))), (⟨2, -1, 1⟩, ((1, 0), (1, 0), (-1, 0))), (⟨2, 1, -1⟩, ((-1, 0), (1, 0), (-1, 0))), (⟨2, 1, 1⟩, ((1, 0), (-1, 0), (-1, 0)))],
  [(⟨-2, -1, -1⟩, ((0, 0), (0, -1), (0, 1))), (⟨-2, -1, 1⟩, ((0, 0), (0, -1), (0, -1))), (⟨-2, 1, -1⟩, ((0, 0), (0, -1), (0, -1))), (⟨-2, 1, 1⟩, ((0, 0), (0, -1), (0, 1))), (⟨-1, -2, -1⟩, ((0, 1), (0, 0), (0, -1))), (⟨-1, -2, 1⟩, ((0, -1), (0, 0), (0, -1))), (⟨-1, -1, -2⟩, ((0, -1), (0, 1), (0, 0))), (⟨-1, -1, 2⟩, ((0, 1), (0, -1), (0, 0))), (⟨-1, 1, -2⟩, ((0, -1), (0, -1), (0, 0))), (⟨-1, 1, 2⟩, ((0, 1), (0, 1), (0, 0))), (⟨-1, 2, -1⟩, ((0, -1), (0, 0), (0, 1))), (⟨-1, 2, 1⟩, ((0, 1), (0, 0), (0, 1))), (⟨1, -2, -1⟩, ((0, -1), (0, 0), (0, -1))), (⟨1, -2, 1⟩, ((0, 1), (0, 0), (0, -1))), (⟨1, -1, -2⟩, ((0, -1), (0, -1), (0, 0))), (⟨1, -1, 2⟩, ((0, 1), (0, 1), (0, 0))), (⟨1, 1, -2⟩, ((0, -1), (0, 1), (0, 0))), (⟨1, 1, 2⟩, ((0, 1), (0, -1), (0, 0))), (⟨1, 2, -1⟩, ((0, 1), (0, 0), (0, 1))), (⟨1, 2, 1⟩, ((0, -1), (0, 0), (0, 1))), (⟨2, -1, -1⟩, ((0, 0), (0, 1), (0, -1))), (⟨2, -1, 1⟩, ((0, 0), (0, 1), (0, 1))), (⟨2, 1, -1⟩, ((0, 0), (0, 1), (0, 1))), (⟨2, 1, 1⟩, ((0, 0), (0, 1), (0, -1)))],
  [(⟨-2, -2, 0⟩, ((0, 1), (0, -1), (0, 0))), (⟨-2, 0, -2⟩, ((0, -1), (0, 0), (0, 1))), (⟨-2, 0, 2⟩, ((0, -1), (0, 0), (0, -1))), (⟨-2, 2, 0⟩, ((0, 1), (0, 1), (0, 0))), (⟨0, -2, -2⟩, ((0, 0), (0, 1), (0, -1))), (⟨0, -2, 2⟩, ((0, 0), (0, 1), (0, 1))), (⟨0, 2, -2⟩, ((0, 0), (0, -1), (0, -1))), (⟨0, 2, 2⟩, ((0, 0), (0, -1), (0, 1))), (⟨2, -2, 0⟩, ((0, -1), (0, -1), (0, 0))), (⟨2, 0, -2⟩, ((0, 1), (0, 0), (0, 1))), (⟨2, 0, 2⟩, ((0, 1), (0, 0), (0, -1))), (⟨2, 2, 0⟩, ((0, -1), (0, 1), (0, 0)))],
  [(⟨-2, -2, 0⟩, ((0, 0), (0, 0), (1, 0))), (⟨-2, 0, -2⟩, ((0, 0), (1, 0), (0, 0))), (⟨-2, 0, 2⟩, ((0, 0), (-1, 0), (0, 0))), (⟨-2, 2, 0⟩, ((0, 0), (0, 0), (-1, 0))), (⟨0, -2, -2⟩, ((1, 0), (0, 0), (0, 0))), (⟨0, -2, 2⟩, ((-1, 0), (0, 0), (0, 0))), (⟨0, 2, -2⟩, ((-1, 0), (0, 0), (0, 0))), (⟨0, 2, 2⟩, ((1, 0), (0, 0), (0, 0))), (⟨2, -2, 0⟩, ((0, 0), (0, 0), (-1, 0))), (⟨2, 0, -2⟩, ((0, 0), (-1, 0), (0, 0))), (⟨2, 0, 2⟩, ((0, 0), (1, 0), (0, 0))), (⟨2, 2, 0⟩, ((0, 0), (0, 0), (1, 0)))],
  [(⟨-3, 0, 0⟩, ((0, 0), (0, -1), (-1, 0))), (⟨0, -3, 0⟩, ((-1, 0), (0, 0), (0, -1))), (⟨0, 0, -3⟩, ((0, -1), (-1, 0), (0, 0))), (⟨0, 0, 3⟩, ((0, 1), (-1, 0), (0, 0))), (⟨0, 3, 0⟩, ((-1, 0), (0, 0), (0, 1))), (⟨3, 0, 0⟩, ((0, 0), (0, 1), (-1, 0)))],
  [(⟨-2, -2, -1⟩, ((1, 1), (-1, -1), (0, 0))), (⟨-2, -2, 1⟩, ((1, -1), (-1, 1), (0, 0))), (⟨-2, -1, -2⟩, ((-1, -1), (0, 0), (1, 1))), (⟨-2, -1, 2⟩, ((-1, 1), (0, 0), (-1, 1))), (⟨-2, 1, -2⟩, ((-1, 1), (0, 0), (1, -1))), (⟨-2, 1, 2⟩, ((-1, -1), (0, 0), (-1, -1))), (⟨-2, 2, -1⟩, ((-1, 1), (-1, 1), (0, 0))), (⟨-2, 2, 1⟩, ((-1, -1), (-1, -1), (0, 0))), (⟨-1, -2, -2⟩, ((0, 0), (1, 1), (-1, -1))), (⟨-1, -2, 2⟩, ((0, 0), (-1, 1), (-1, 1))), (⟨-1, 2, -2⟩, ((0, 0), (-1, 1), (-1, 1))), (⟨-1, 2, 2⟩, ((0, 0), (1, 1), (-1, -1))), (⟨1, -2, -2⟩, ((0, 0), (1, -1), (-1, 1))), (⟨1, -2, 2⟩, ((0, 0), (-1, -1), (-1, -1))), (⟨1, 2, -2⟩, ((0, 0), (-1, -1), (-1, -1))), (⟨1, 2, 2⟩, ((0, 0), (1, -1), (-1, 1))), (⟨2, -2, -1⟩, ((-1, 1), (-1, 1), (0, 0))), (⟨2, -2, 1⟩, ((-1, -1), (-1, -1), (0, 0))), (⟨2, -1, -2⟩, ((-1, 1), (0, 0), (-1, 1))), (⟨2, -1, 2⟩, ((-1, -1), (0, 0), (1, 1))), (⟨2, 1, -2⟩, ((-1, -1), (0, 0), (-1, -1))), (⟨2, 1, 2⟩, ((-1, 1), (0, 0), (1, -1))), (⟨2, 2, -1⟩, ((1, 1), (-1, -1), (0, 0))), (⟨2, 2, 1⟩, ((1, -1), (-1, 1), (0, 0)))],
  [(⟨-2, -2, -1⟩, ((-1, 1), (-1, 1), (4, -4))), (⟨-2, -2, 1⟩, ((-1, -1), (-1, -1), (-4, -4))), (⟨-2, -1, -2⟩, ((-1, 1), (4, -4), (-1, 1))), (⟨-2, -1, 2⟩, ((-1, -1), (4, 4), (1, 1))), (⟨-2, 1, -2⟩, ((-1, -1), (-4, -4), (-1, -1))), (⟨-2, 1, 2⟩, ((-1, 1), (-4, 4), (1, -1))), (⟨-2, 2, -1⟩, ((1, 1), (-1, -1), (-4, -4))), (⟨-2, 2, 1⟩, ((1, -1), (-1, 1), (4, -4))), (⟨-1, -2, -2⟩, ((4, -4), (-1, 1), (-1, 1))), (⟨-1, -2, 2⟩, ((-4, -4), (1, 1), (-1, -1))), (⟨-1, 2, -2⟩, ((4, 4), (1, 1), (-1, -1))), (⟨-1, 2, 2⟩, ((-4, 4), (-1, 1), (-1, 1))), (⟨1, -2, -2⟩, ((-4, -4), (-1, -1), (-1, -1))), (⟨1, -2, 2⟩, ((4, -4), (1, -1), (-1, 1))), (⟨1, 2, -2⟩, ((-4, 4), (1, -1), (-1, 1))), (⟨1, 2, 2⟩, ((4, 4), (-1, -1), (-1, -1))), (⟨2, -2, -1⟩, ((1, 1), (-1, -1), (4, 4))), (⟨2, -2, 1⟩, ((1, -1), (-1, 1), (-4, 4))), (⟨2, -1, -2⟩, ((-1, -1), (-4, -4), (1, 1))), (⟨2, -1, 2⟩, ((-1, 1), (-4, 4), (-1, 1))), (⟨2, 1, -2⟩, ((-1, 1), (4, -4), (1, -1))), (⟨2, 1, 2⟩, ((-1, -1), (4, 4), (-1, -1))), (⟨2, 2, -1⟩, ((-1, 1), (-1, 1), (-4, 4))), (⟨2, 2, 1⟩, ((-1, -1), (-1, -1), (4, 4)))],
  [(⟨-3, -1, 0⟩, ((1, 0), (-3, 0), (0, 0))), (⟨-3, 0, -1⟩, ((1, 0), (0, 0), (-3, 0))), (⟨-3, 0, 1⟩, ((1, 0), (0, 0), (3, 0))), (⟨-3, 1, 0⟩, ((-1, 0), (-3, 0), (0, 0))), (⟨-1, -3, 0⟩, ((-3, 0), (1, 0), (0, 0))), (⟨-1, 0, -3⟩, ((-3, 0), (0, 0), (1, 0))), (⟨-1, 0, 3⟩, ((-3, 0), (0, 0), (-1, 0))), (⟨-1, 3, 0⟩, ((3, 0), (1, 0), (0, 0))), (⟨0, -3, -1⟩, ((0, 0), (1, 0), (-3, 0))), (⟨0, -3, 1⟩, ((0, 0), (-1, 0), (-3, 0))), (⟨0, -1, -3⟩, ((0, 0), (-3, 0), (1, 0))), (⟨0, -1, 3⟩, ((0, 0), (3, 0), (1, 0))), (⟨0, 1, -3⟩, ((0, 0), (3, 0), (1, 0))), (⟨0, 1, 3⟩, ((0, 0), (-3, 0), (1, 0))), (⟨0, 3, -1⟩, ((0, 0), (-1, 0), (-3, 0))), (⟨0, 3, 1⟩, ((0, 0), (1, 0), (-3, 0))), (⟨1, -3, 0⟩, ((3, 0), (1, 0), (0, 0))), (⟨1, 0, -3⟩, ((-3, 0), (0, 0), (-1, 0))), (⟨1, 0, 3⟩, ((-3, 0), (0, 0), (1, 0))), (⟨1, 3, 0⟩, ((-3, 0), (1, 0), (0, 0))), (⟨3, -1, 0⟩, ((-1, 0), (-3, 0), (0, 0))), (⟨3, 0, -1⟩, ((1, 0), (0, 0), (3, 0))), (⟨3, 0, 1⟩, ((1, 0), (0, 0), (-3, 0))), (⟨3, 1, 0⟩, ((1, 0), (-3, 0), (0, 0)))],
  [(⟨-3, -1, 0⟩, ((0, 0), (0, 0), (0, 1))), (⟨-3, 0, -1⟩, ((0, 0), (0, -1), (0, 0))), (⟨-3, 0, 1⟩, ((0, 0), (0, 1), (0, 0))), (⟨-3, 1, 0⟩, ((0, 0), (0, 0), (0, 1))), (⟨-1, -3, 0⟩, ((0, 0), (0, 0), (0, -1))), (⟨-1, 0, -3⟩, ((0, 0), (0, 1), (0, 0))), (⟨-1, 0, 3⟩, ((0, 0), (0, -1), (0, 0))), (⟨-1, 3, 0⟩, ((0, 0), (0, 0), (0, -1))), (⟨0, -3, -1⟩, ((0, 1), (0, 0), (0, 0))), (⟨0, -3, 1⟩, ((0, 1), (0, 0), (0, 0))), (⟨0, -1, -3⟩, ((0, -1), (0, 0), (0, 0))), (⟨0, -1, 3⟩, ((0, -1), (0, 0), (0, 0))), (⟨0, 1, -3⟩, ((0, 1), (0, 0), (0, 0))), (⟨0, 1, 3⟩, ((0, 1), (0, 0), (0, 0))), (⟨0, 3, -1⟩, ((0, -1), (0, 0), (0, 0))), (⟨0, 3, 1⟩, ((0, -1), (0, 0), (0, 0))), (⟨1, -3, 0⟩, ((0, 0), (0, 0), (0, 1))), (⟨1, 0, -3⟩, ((0, 0), (0, 1), (0, 0))), (⟨1, 0, 3⟩, ((0, 0), (0, -1), (0, 0))), (⟨1, 3, 0⟩, ((0, 0), (0, 0), (0, 1))), (⟨3, -1, 0⟩, ((0, 0), (0, 0), (0, -1))), (⟨3, 0, -1⟩, ((0, 0), (0, -1), (0, 0))), (⟨3, 0, 1⟩, ((0, 0), (0, 1), (0, 0))), (⟨3, 1, 0⟩, ((0, 0), (0, 0), (0, -1)))]
]
def a2_10_sh : List Int := [1, 2, 2, 5, 5, 6, 6, 8, 8, 9, 9, 9, 10, 10]
def a2_10_n2 : List Int := [12, 24, 12, 120, 24, 72, 48, 24, 12, 12, 96, 864, 240, 24]

set_option maxHeartbeats 2000000 in
def a2_10_ws : List VecZI := [
  [(⟨-2, 0, 0⟩, ((0, 2), (0, 0), (0, 0))), (⟨-1, -1, 0⟩, ((2, 0), (-2, 0), (0, 2))), (⟨-1, 0, -1⟩, ((-2, 0), (0, 2), (2, 0))), (⟨-1, 0, 1⟩, ((-2, 0), (0, -2), (-2, 0))), (⟨-1, 1, 0⟩, ((-2, 0), (-2, 0), (0, 2))), (⟨0, -2, 0⟩, ((0, 0), (0, 2), (0, 0))), (⟨0, -1, -1⟩, ((0, 2), (2, 0), (-2, 0))), (⟨0, -1, 1⟩, ((0, 2), (-2, 0), (-2, 0))), (⟨0, 0, -2⟩, ((0, 0), (0, 0), (0, 2))), (⟨0, 0, 2⟩, ((0, 0), (0, 0), (0, -2))), (⟨0, 1, -1⟩, ((0, -2), (-2, 0), (-2, 0))), (⟨0, 1, 1⟩, ((0, -2), (2, 0), (-2, 0))), (⟨0, 2, 0⟩, ((0, 0), (0, -2), (0, 0))), (⟨1, -1, 0⟩, ((-2, 0), (-2, 0), (0, -2))), (⟨1, 0, -1⟩, ((-2, 0), (0, 2), (-2, 0))), (⟨1, 0, 1⟩, ((-2, 0), (0, -2), (2, 0))), (⟨1, 1, 0⟩, ((2, 0), (-2, 0), (0, -2))), (⟨2, 0, 0⟩, ((0, -2), (0, 0), (0, 0)))],
  [(⟨-2, -1, 0⟩, ((1, 0), (-1, 0), (0, 1))), (⟨-2, 0, -1⟩, ((0, 1), (1, 0), (0, -1))), (⟨-2, 0, 1⟩, ((0, -1), (1, 0), (0, -1))), (⟨-2, 1, 0⟩, ((1, 0), (1, 0), (0, -1))), (⟨-1, -2, 0⟩, ((0, -1), (0, 1), (1, 0))), (⟨-1, -1, -1⟩, ((-1, -1), (-1, -1), (-1, -1))), (⟨-1, -1, 1⟩, ((1, -1), (1, -1), (-1, 1))), (⟨-1, 0, -2⟩, ((-1, 0), (0, 1), (1, 0))), (⟨-1, 0, 0⟩, ((0, 0), (0, -4), (4, 0))), (⟨-1, 0, 2⟩, ((1, 0), (0, 1), (1, 0))), (⟨-1, 1, -1⟩, ((1, -1), (-1, 1), (1, -1))), (⟨-1, 1, 1⟩, ((-1, -1), (1, 1), (1, 1))), (⟨-1, 2, 0⟩, ((0, 1), (0, 1), (1, 0))), (⟨0, -2, -1⟩, ((0, 1), (1, 0), (-1, 0))), (⟨0, -2, 1⟩, ((0, -1), (1, 0), (1, 0))), (⟨0, -1, -2⟩, ((1, 0), (0, -1), (0, 1))), (⟨0, -1, 0⟩, ((4, 0), (0, 0), (0, -4))), (⟨0, -1, 2⟩, ((1, 0), (0, 1), (0, 1))), (⟨0, 0, -1⟩, ((0, -4), (4, 0), (0, 0))), (⟨0, 0, 1⟩, ((0, 4), (4, 0), (0, 0))), (⟨0, 1, -2⟩, ((1, 0), (0, -1), (0, -1))), (⟨0, 1, 0⟩, ((4, 0), (0, 0), (0, 4))), (⟨0, 1, 2⟩, ((1, 0), (0, 1), (0, -1))), (⟨0, 2, -1⟩, ((0, 1), (1, 0), (1, 0))), (⟨0, 2, 1⟩, ((0, -1), (1, 0), (-1, 0))), (⟨1, -2, 0⟩, ((0, -1), (0, -1), (1, 0))), (⟨1, -1, -1⟩, ((-1, 1), (1, -1), (1, -1))), (⟨1, -1, 1⟩, ((1, 1), (-1, -1), (1, 1))), (⟨1, 0, -2⟩, ((1, 0), (0, -1), (1, 0))), (⟨1, 0, 0⟩, ((0, 0), (0, 4), (4, 0))), (⟨1, 0, 2⟩, ((-1, 0), (0, -1), (1, 0))), (⟨1, 1, -1⟩, ((1, 1), (1, 1), (-1, -1))), (⟨1, 1, 1⟩, ((-1, 1), (-1, 1), (-1, 1))), (⟨1, 2, 0⟩, ((0, 1), (0, -1), (1, 0))), (⟨2, -1, 0⟩, ((1, 0), (1, 0), (0, 1))), (⟨2, 0, -1⟩, ((0, 1), (1, 0), (0, 1))), (⟨2, 0, 1⟩, ((0, -1), (1, 0), (0, 1))), (⟨2, 1, 0⟩, ((1, 0), (-1, 0), (0, -1)))],
  [(⟨-2, -1, 0⟩, ((-1, 0), (0, 0), (0, 0))), (⟨-2, 0, -1⟩, ((0, -1), (0, 0), (0, 0))), (⟨-2, 0, 1⟩, ((0, 1), (0, 0), (0, 0))), (⟨-2, 1, 0⟩, ((-1, 0), (0, 0), (0, 0))), (⟨-1, -2, 0⟩, ((0, 0), (0, -1), (0, 0))), (⟨-1, -1, -1⟩, ((-1, -1), (-1, -1), (-1, -1))), (⟨-1, -1, 1⟩, ((1, -1), (1, -1), (-1, 1))), (⟨-1, 0, -2⟩, ((0, 0), (0, 0), (-1, 0))), (⟨-1, 0, 0⟩, ((0, 0), (0, -2), (2, 0))), (⟨-1, 0, 2⟩, ((0, 0), (0, 0), (-1, 0))), (⟨-1, 1, -1⟩, ((1, -1), (-1, 1), (1, -1))), (⟨-1, 1, 1⟩, ((-1, -1), (1, 1), (1, 1))), (⟨-1, 2, 0⟩, ((0, 0), (0, -1), (0, 0))), (⟨0, -2, -1⟩, ((0, 0), (-1, 0), (0, 0))), (⟨0, -2, 1⟩, ((0, 0), (-1, 0), (0, 0))), (⟨0, -1, -2⟩, ((0, 0), (0, 0), (0, -1))), (⟨0, -1, 0⟩, ((2, 0), (0, 0), (0, -2))), (⟨0, -1, 2⟩, ((0, 0), (0, 0), (0, -1))), (⟨0, 0, -1⟩, ((0, -2), (2, 0), (0, 0))), (⟨0, 0, 1⟩, ((0, 2), (2, 0), (0, 0))), (⟨0, 1, -2⟩, ((0, 0), (0, 0), (0, 1))), (⟨0, 1, 0⟩, ((2, 0), (0, 0), (0, 2))), (⟨0, 1, 2⟩, ((0, 0), (0, 0), (0, 1))), (⟨0, 2, -1⟩, ((0, 0), (-1, 0), (0, 0))), (⟨0, 2, 1⟩, ((0, 0), (-1, 0), (0, 0))), (⟨1, -2, 0⟩, ((0, 0), (0, 1), (0, 0))), (⟨1, -1, -1⟩, ((-1, 1), (1, -1), (1, -1))), (⟨1, -1, 1⟩, ((1, 1), (-1, -1), (1, 1))), (⟨1, 0, -2⟩, ((0, 0), (0, 0), (-1, 0))), (⟨1, 0, 0⟩, ((0, 0), (0, 2), (2, 0))), (⟨1, 0, 2⟩, ((0, 0), (0, 0), (-1, 0))), (⟨1, 1, -1⟩, ((1, 1), (1, 1), (-1, -1))), (⟨1, 1, 1⟩, ((-1, 1), (-1, 1), (-1, 1))), (⟨1, 2, 0⟩, ((0, 0), (0, 1), (0, 0))), (⟨2, -1, 0⟩, ((-1, 0), (0, 0), (0, 0))), (⟨2, 0, -1⟩, ((0, -1), (0, 0), (0, 0))), (⟨2, 0, 1⟩, ((0, 1), (0, 0), (0, 0))), (⟨2, 1, 0⟩, ((-1, 0), (0, 0), (0, 0)))],
  [(⟨-3, -1, 0⟩, ((2, 0), (-1, 0), (0, 1))), (⟨-3, 0, -1⟩, ((2, 0), (0, -1), (-1, 0))), (⟨-3, 0, 1⟩, ((2, 0), (0, 1), (1, 0))), (⟨-3, 1, 0⟩, ((-2, 0), (-1, 0), (0, 1))), (⟨-2, -2, 0⟩, ((0, -3), (0, 3), (4, 0))), (⟨-2, -1, -1⟩, ((0, 0), (-1, 2), (-1, -2))), (⟨-2, -1, 1⟩, ((0, 0), (1, 2), (-1, 2))), (⟨-2, 0, -2⟩, ((0, 3), (4, 0), (0, -3))), (⟨-2, 0, 0⟩, ((0, 8), (0, 0), (0, 0))), (⟨-2, 0, 2⟩, ((0, 3), (-4, 0), (0, 3))), (⟨-2, 1, -1⟩, ((0, 0), (1, 2), (-1, 2))), (⟨-2, 1, 1⟩, ((0, 0), (-1, 2), (-1, -2))), (⟨-2, 2, 0⟩, ((0, -3), (0, -3), (-4, 0))), (⟨-1, -3, 0⟩, ((-1, 0), (2, 0), (0, -1))), (⟨-1, -2, -1⟩, ((-1, -2), (0, 0), (-1, 2))), (⟨-1, -2, 1⟩, ((-1, 2), (0, 0), (1, 2))), (⟨-1, -1, -2⟩, ((-1, 2), (-1, -2), (0, 0))), (⟨-1, -1, 0⟩, ((3, 0), (-3, 0), (0, -2))), (⟨-1, -1, 2⟩, ((-1, -2), (-1, 2), (0, 0))), (⟨-1, 0, -3⟩, ((-1, 0), (0, 1), (2, 0))), (⟨-1, 0, -1⟩, ((-3, 0), (0, -2), (3, 0))), (⟨-1, 0, 1⟩, ((-3, 0), (0, 2), (-3, 0))), (⟨-1, 0, 3⟩, ((-1, 0), (0, -1), (-2, 0))), (⟨-1, 1, -2⟩, ((1, 2), (-1, 2), (0, 0))), (⟨-1, 1, 0⟩, ((-3, 0), (-3, 0), (0, -2))), (⟨-1, 1, 2⟩, ((1, -2), (-1, -2), (0, 0))), (⟨-1, 2, -1⟩, ((-1, 2), (0, 0), (-1, -2))), (⟨-1, 2, 1⟩, ((-1, -2), (0, 0), (1, -2))), (⟨-1, 3, 0⟩, ((1, 0), (2, 0), (0, -1))), (⟨0, -3, -1⟩, ((0, 1), (2, 0), (-1, 0))), (⟨0, -3, 1⟩, ((0, 1), (-2, 0), (-1, 0))), (⟨0, -2, -2⟩, ((4, 0), (0, -3), (0, 3))), (⟨0, -2, 0⟩, ((0, 0), (0, 8), (0, 0))), (⟨0, -2, 2⟩, ((-4, 0), (0, -3), (0, -3))), (⟨0, -1, -3⟩, ((0, -1), (-1, 0), (2, 0))), (⟨0, -1, -1⟩, ((0, -2), (3, 0), (-3, 0))), (⟨0, -1, 1⟩, ((0, -2), (-3, 0), (-3, 0))), (⟨0, -1, 3⟩, ((0, -1), (1, 0), (2, 0))), (⟨0, 0, -2⟩, ((0, 0), (0, 0), (0, 8))), (⟨0, 0, 2⟩, ((0, 0), (0, 0), (0, -8))), (⟨0, 1, -3⟩, ((0, 1), (1, 0), (2, 0))), (⟨0, 1, -1⟩, ((0, 2), (-3, 0), (-3, 0))), (⟨0, 1, 1⟩, ((0, 2), (3, 0), (-3, 0))), (⟨0, 1, 3⟩, ((0, 1), (-1, 0), (2, 0))), (⟨0, 2, -2⟩, ((-4, 0), (0, 3), (0, 3))), (⟨0, 2, 0⟩, ((0, 0), (0, -8), (0, 0))), (⟨0, 2, 2⟩, ((4, 0), (0, 3), (0, -3))), (⟨0, 3, -1⟩, ((0, -1), (-2, 0), (-1, 0))), (⟨0, 3, 1⟩, ((0, -1), (2, 0), (-1, 0))), (⟨1, -3, 0⟩, ((1, 0), (2, 0), (0, 1))), (⟨1, -2, -1⟩, ((-1, 2), (0, 0), (1, 2))), (⟨1, -2, 1⟩, ((-1, -2), (0, 0), (-1, 2))), (⟨1, -1, -2⟩, ((1, 2), (-1, 2), (0, 0))), (⟨1, -1, 0⟩, ((-3, 0), (-3, 0), (0, 2))), (⟨1, -1, 2⟩, ((1, -2), (-1, -2), (0, 0))), (⟨1, 0, -3⟩, ((-1, 0), (0, 1), (-2, 0))), (⟨1, 0, -1⟩, ((-3, 0), (0, -2), (-3, 0))), (⟨1, 0, 1⟩, ((-3, 0), (0, 2), (3, 0))), (⟨1, 0, 3⟩, ((-1, 0), (0, -1), (2, 0))), (⟨1, 1, -2⟩, ((-1, 2), (-1, -2), (0, 0))), (⟨1, 1, 0⟩, ((3, 0), (-3, 0), (0, 2))), (⟨1, 1, 2⟩, ((-1, -2), (-1, 2), (0, 0))), (⟨1, 2, -1⟩, ((-1, -2), (0, 0), (1, -2))), (⟨1, 2, 1⟩, ((-1, 2), (0, 0), (-1, -2))), (⟨1, 3, 0⟩, ((-1, 0), (2, 0), (0, 1))), (⟨2, -2, 0⟩, ((0, 3), (0, 3), (-4, 0))), (⟨2, -1, -1⟩, ((0, 0), (-1, -2), (-1, 2))), (⟨2, -1, 1⟩, ((0, 0), (1, -2), (-1, -2))), (⟨2, 0, -2⟩, ((0, -3), (-4, 0), (0, -3))), (⟨2, 0, 0⟩, ((0, -8), (0, 0), (0, 0))), (⟨2, 0, 2⟩, ((0, -3), (4, 0), (0, 3))), (⟨2, 1, -1⟩, ((0, 0), (1, -2), (-1, -2))), (⟨2, 1, 1⟩, ((0, 0), (-1, -2), (-1, 2))), (⟨2, 2, 0⟩, ((0, 3), (0, -3), (4, 0))), (⟨3, -1, 0⟩, ((-2, 0), (-1, 0), (0, -1))), (⟨3, 0, -1⟩, ((2, 0), (0, -1), (1, 0))), (⟨3, 0, 1⟩, ((2, 0), (0, 1), (-1, 0))), (⟨3, 1, 0⟩, ((2, 0), (-1, 0), (0, -1)))],
  [(⟨-3, -1, 0⟩, ((-1, 0), (0, 0), (0, 0))), (⟨-3, 0, -1⟩, ((-1, 0), (0, 0), (0, 0))), (⟨-3, 0, 1⟩, ((-1, 0), (0, 0), (0, 0))), (⟨-3, 1, 0⟩, ((1, 0), (0, 0), (0, 0))), (⟨-2, -2, 0⟩, ((0, 1), (0, -1), (0, 0))), (⟨-2, -1, -1⟩, ((0, 0), (-1, 0), (-1, 0))), (⟨-2, -1, 1⟩, ((0, 0), (1, 0), (-1, 0))), (⟨-2, 0, -2⟩, ((0, -1), (0, 0), (0, 1))), (⟨-2, 0, 2⟩, ((0, -1), (0, 0), (0, -1))), (⟨-2, 1, -1⟩, ((0, 0), (1, 0), (-1, 0))), (⟨-2, 1, 1⟩, ((0, 0), (-1, 0), (-1, 0))), (⟨-2, 2, 0⟩, ((0, 1), (0, 1), (0, 0))), (⟨-1, -3, 0⟩, ((0, 0), (-1, 0), (0, 0))), (⟨-1, -2, -1⟩, ((-1, 0), (0, 0), (-1, 0))), (⟨-1, -2, 1⟩, ((-1, 0), (0, 0), (1, 0))), (⟨-1, -1, -2⟩, ((-1, 0), (-1, 0), (0, 0))), (⟨-1, -1, 0⟩, ((1, 0), (-1, 0), (0, 0))), (⟨-1, -1, 2⟩, ((-1, 0), (-1, 0), (0, 0))), (⟨-1, 0, -3⟩, ((0, 0), (0, 0), (-1, 0))), (⟨-1, 0, -1⟩, ((-1, 0), (0, 0), (1, 0))), (⟨-1, 0, 1⟩, ((-1, 0), (0, 0), (-1, 0))), (⟨-1, 0, 3⟩, ((0, 0), (0, 0), (1, 0))), (⟨-1, 1, -2⟩, ((1, 0), (-1, 0), (0, 0))), (⟨-1, 1, 0⟩, ((-1, 0), (-1, 0), (0, 0))), (⟨-1, 1, 2⟩, ((1, 0), (-1, 0), (0, 0))), (⟨-1, 2, -1⟩, ((-1, 0), (0, 0), (-1, 0))), (⟨-1, 2, 1⟩, ((-1, 0), (0, 0), (1, 0))), (⟨-1, 3, 0⟩, ((0, 0), (-1, 0), (0, 0))), (⟨0, -3, -1⟩, ((0, 0), (-1, 0), (0, 0))), (⟨0, -3, 1⟩, ((0, 0), (1, 0), (0, 0))), (⟨0, -2, -2⟩, ((0, 0), (0, 1), (0, -1))), (⟨0, -2, 2⟩, ((0, 0), (0, 1), (0, 1))), (⟨0, -1, -3⟩, ((0, 0), (0, 0), (-1, 0))), (⟨0, -1, -1⟩, ((0, 0), (1, 0), (-1, 0))), (⟨0, -1, 1⟩, ((0, 0), (-1, 0), (-1, 0))), (⟨0, -1, 3⟩, ((0, 0), (0, 0), (-1, 0))), (⟨0, 1, -3⟩, ((0, 0), (0, 0), (-1, 0))), (⟨0, 1, -1⟩, ((0, 0), (-1, 0), (-1, 0))), (⟨0, 1, 1⟩, ((0, 0), (1, 0), (-1, 0))), (⟨0, 1, 3⟩, ((0, 0), (0, 0), (-1, 0))), (⟨0, 2, -2⟩, ((0, 0), (0, -1), (0, -1))), (⟨0, 2, 2⟩, ((0, 0), (0, -1), (0, 1))), (⟨0, 3, -1⟩, ((0, 0), (1, 0), (0, 0))), (⟨0, 3, 1⟩, ((0, 0), (-1, 0), (0, 0))), (⟨1, -3, 0⟩, ((0, 0), (-1, 0), (0, 0))), (⟨1, -2, -1⟩, ((-1, 0), (0, 0), (1, 0))), (⟨1, -2, 1⟩, ((-1, 0), (0, 0), (-1, 0))), (⟨1, -1, -2⟩, ((1, 0), (-1, 0), (0, 0))), (⟨1, -1, 0⟩, ((-1, 0), (-1, 0), (0, 0))), (⟨1, -1, 2⟩, ((1, 0), (-1, 0), (0, 0))), (⟨1, 0, -3⟩, ((0, 0), (0, 0), (1, 0))), (⟨1, 0, -1⟩, ((-1, 0), (0, 0), (-1, 0))), (⟨1, 0, 1⟩, ((-1, 0), (0, 0), (1, 0))), (⟨1, 0, 3⟩, ((0, 0), (0, 0), (-1, 0))), (⟨1, 1, -2⟩, ((-1, 0), (-1, 0), (0, 0))), (⟨1, 1, 0⟩, ((1, 0), (-1, 0), (0, 0))), (⟨1, 1, 2⟩, ((-1, 0), (-1, 0), (0, 0))), (⟨1, 2, -1⟩, ((-1, 0), (0, 0), (1, 0))), (⟨1, 2, 1⟩, ((-1, 0), (0, 0), (-1, 0))), (⟨1, 3, 0⟩, ((0, 0), (-1, 0), (0, 0))), (⟨2, -2, 0⟩, ((0, -1), (0, -1), (0, 0))), (⟨2, -1, -1⟩, ((0, 0), (-1, 0), (-1, 0))), (⟨2, -1, 1⟩, ((0, 0), (1, 0), (-1, 0))), (⟨2, 0, -2⟩, ((0, 1), (0, 0), (0, 1))), (⟨2, 0, 2⟩, ((0, 1), (0, 0), (0, -1))), (⟨2, 1, -1⟩, ((0, 0), (1, 0), (-1, 0))), (⟨2, 1, 1⟩, ((0, 0), (-1, 0), (-1, 0))), (⟨2, 2, 0⟩, ((0, -1), (0, 1), (0, 0))), (⟨3, -1, 0⟩, ((1, 0), (0, 0), (0, 0))), (⟨3, 0, -1⟩, ((-1, 0), (0, 0), (0, 0))), (⟨3, 0, 1⟩, ((-1, 0), (0, 0), (0, 0))), (⟨3, 1, 0⟩, ((-1, 0), (0, 0), (0, 0)))],
  [(⟨-3, -1, -1⟩, ((1, -1), (-1, 0), (0, 1))), (⟨-3, -1, 1⟩, ((-1, -1), (1, 0), (0, -1))), (⟨-3, 1, -1⟩, ((-1, -1), (-1, 0), (0, 1))), (⟨-3, 1, 1⟩, ((1, -1), (1, 0), (0, -1))), (⟨-2, -2, -1⟩, ((-1, -2), (2, 1), (1, -1))), (⟨-2, -2, 1⟩, ((-1, 2), (2, -1), (-1, -1))), (⟨-2, -1, -2⟩, ((2, 1), (1, -1), (-1, -2))), (⟨-2, -1, 0⟩, ((2, 0), (0, 0), (0, 2))), (⟨-2, -1, 2⟩, ((2, -1), (1, 1), (1, -2))), (⟨-2, 0, -1⟩, ((0, 2), (2, 0), (0, 0))), (⟨-2, 0, 1⟩, ((0, -2), (2, 0), (0, 0))), (⟨-2, 1, -2⟩, ((2, -1), (-1, -1), (-1, 2))), (⟨-2, 1, 0⟩, ((2, 0), (0, 0), (0, -2))), (⟨-2, 1, 2⟩, ((2, 1), (-1, 1), (1, 2))), (⟨-2, 2, -1⟩, ((1, -2), (2, -1), (-1, -1))), (⟨-2, 2, 1⟩, ((1, 2), (2, 1), (1, -1))), (⟨-1, -3, -1⟩, ((0, 1), (1, -1), (-1, 0))), (⟨-1, -3, 1⟩, ((0, 1), (-1, -1), (-1, 0))), (⟨-1, -2, -2⟩, ((1, -1), (-1, -2), (2, 1))), (⟨-1, -2, 0⟩, ((0, 0), (0, 2), (2, 0))), (⟨-1, -2, 2⟩, ((-1, -1), (1, -2), (2, -1))), (⟨-1, -1, -3⟩, ((-1, 0), (0, 1), (1, -1))), (⟨-1, -1, 3⟩, ((1, 0), (0, 1), (1, 1))), (⟨-1, 0, -2⟩, ((0, 0), (0, 2), (2, 0))), (⟨-1, 0, 2⟩, ((0, 0), (0, 2), (2, 0))), (⟨-1, 1, -3⟩, ((1, 0), (0, -1), (-1, -1))), (⟨-1, 1, 3⟩, ((-1, 0), (0, -1), (-1, 1))), (⟨-1, 2, -2⟩, ((1, 1), (1, -2), (2, -1))), (⟨-1, 2, 0⟩, ((0, 0), (0, 2), (2, 0))), (⟨-1, 2, 2⟩, ((-1, 1), (-1, -2), (2, 1))), (⟨-1, 3, -1⟩, ((0, 1), (1, 1), (1, 0))), (⟨-1, 3, 1⟩, ((0, 1), (-1, 1), (1, 0))), (⟨0, -2, -1⟩, ((0, 2), (2, 0), (0, 0))), (⟨0, -2, 1⟩, ((0, -2), (2, 0), (0, 0))), (⟨0, -1, -2⟩, ((2, 0), (0, 0), (0, 2))), (⟨0, -1, 2⟩, ((2, 0), (0, 0), (0, 2))), (⟨0, 1, -2⟩, ((2, 0), (0, 0), (0, -2))), (⟨0, 1, 2⟩, ((2, 0), (0, 0), (0, -2))), (⟨0, 2, -1⟩, ((0, 2), (2, 0), (0, 0))), (⟨0, 2, 1⟩, ((0, -2), (2, 0), (0, 0))), (⟨1, -3, -1⟩, ((0, -1), (-1, -1), (1, 0))), (⟨1, -3, 1⟩, ((0, -1), (1, -1), (1, 0))), (⟨1, -2, -2⟩, ((-1, -1), (-1, 2), (2, -1))), (⟨1, -2, 0⟩, ((0, 0), (0, -2), (2, 0))), (⟨1, -2, 2⟩, ((1, -1), (1, 2), (2, 1))), (⟨1, -1, -3⟩, ((-1, 0), (0, 1), (-1, -1))), (⟨1, -1, 3⟩, ((1, 0), (0, 1), (-1, 1))), (⟨1, 0, -2⟩, ((0, 0), (0, -2), (2, 0))), (⟨1, 0, 2⟩, ((0, 0), (0, -2), (2, 0))), (⟨1, 1, -3⟩, ((1, 0), (0, -1), (1, -1))), (⟨1, 1, 3⟩, ((-1, 0), (0, -1), (1, 1))), (⟨1, 2, -2⟩, ((-1, 1), (1, 2), (2, 1))), (⟨1, 2, 0⟩, ((0, 0), (0, -2), (2, 0))), (⟨1, 2, 2⟩, ((1, 1), (-1, 2), (2, -1))), (⟨1, 3, -1⟩, ((0, -1), (-1, 1), (-1, 0))), (⟨1, 3, 1⟩, ((0, -1), (1, 1), (-1, 0))), (⟨2, -2, -1⟩, ((1, -2), (2, -1), (1, 1))), (⟨2, -2, 1⟩, ((1, 2), (2, 1), (-1, 1))), (⟨2, -1, -2⟩, ((2, -1), (-1, -1), (1, -2))), (⟨2, -1, 0⟩, ((2, 0), (0, 0), (0, 2))), (⟨2, -1, 2⟩, ((2, 1), (-1, 1), (-1, -2))), (⟨2, 0, -1⟩, ((0, 2), (2, 0), (0, 0))), (⟨2, 0, 1⟩, ((0, -2), (2, 0), (0, 0))), (⟨2, 1, -2⟩, ((2, 1), (1, -1), (1, 2))), (⟨2, 1, 0⟩, ((2, 0), (0, 0), (0, -2))), (⟨2, 1, 2⟩, ((2, -1), (1, 1), (-1, 2))), (⟨2, 2, -1⟩, ((-1, -2), (2, 1), (-1, 1))), (⟨2, 2, 1⟩, ((-1, 2), (2, -1), (1, 1))), (⟨3, -1, -1⟩, ((1, 1), (1, 0), (0, 1))), (⟨3, -1, 1⟩, ((-1, 1), (-1, 0), (0, -1))), (⟨3, 1, -1⟩, ((-1, 1), (1, 0), (0, 1))), (⟨3, 1, 1⟩, ((1, 1), (-1, 0), (0, -1)))],
  [(⟨-3, -1, -1⟩, ((-1, 1), (0, 0), (0, 0))), (⟨-3, -1, 1⟩, ((1, 1), (0, 0), (0, 0))), (⟨-3, 1, -1⟩, ((1, 1), (0, 0), (0, 0))), (⟨-3, 1, 1⟩, ((-1, 1), (0, 0), (0, 0))), (⟨-2, -2, -1⟩, ((2, 0), (0, -2), (-1, 1))), (⟨-2, -2, 1⟩, ((2, 0), (0, 2), (1, 1))), (⟨-2, -1, -2⟩, ((0, -2), (-1, 1), (2, 0))), (⟨-2, -1, 0⟩, ((0, 0), (2, 0), (0, 0))), (⟨-2, -1, 2⟩, ((0, 2), (-1, -1), (-2, 0))), (⟨-2, 0, -1⟩, ((0, 0), (0, 0), (0, 2))), (⟨-2, 0, 1⟩, ((0, 0), (0, 0), (0, 2))), (⟨-2, 1, -2⟩, ((0, 2), (1, 1), (2, 0))), (⟨-2, 1, 0⟩, ((0, 0), (-2, 0), (0, 0))), (⟨-2, 1, 2⟩, ((0, -2), (1, -1), (-2, 0))), (⟨-2, 2, -1⟩, ((-2, 0), (0, 2), (1, 1))), (⟨-2, 2, 1⟩, ((-2, 0), (0, -2), (-1, 1))), (⟨-1, -3, -1⟩, ((0, 0), (-1, 1), (0, 0))), (⟨-1, -3, 1⟩, ((0, 0), (1, 1), (0, 0))), (⟨-1, -2, -2⟩, ((-1, 1), (2, 0), (0, -2))), (⟨-1, -2, 0⟩, ((0, 2), (0, 0), (0, 0))), (⟨-1, -2, 2⟩, ((1, 1), (-2, 0), (0, 2))), (⟨-1, -1, -3⟩, ((0, 0), (0, 0), (-1, 1))), (⟨-1, -1, -1⟩, ((1, 1), (1, 1), (1, 1))), (⟨-1, -1, 1⟩, ((-1, 1), (-1, 1), (1, -1))), (⟨-1, -1, 3⟩, ((0, 0), (0, 0), (-1, -1))), (⟨-1, 0, -2⟩, ((2, 0), (0, 0), (0, 0))), (⟨-1, 0, 2⟩, ((-2, 0), (0, 0), (0, 0))), (⟨-1, 1, -3⟩, ((0, 0), (0, 0), (1, 1))), (⟨-1, 1, -1⟩, ((-1, 1), (1, -1), (-1, 1))), (⟨-1, 1, 1⟩, ((1, 1), (-1, -1), (-1, -1))), (⟨-1, 1, 3⟩, ((0, 0), (0, 0), (1, -1))), (⟨-1, 2, -2⟩, ((-1, -1), (-2, 0), (0, 2))), (⟨-1, 2, 0⟩, ((0, -2), (0, 0), (0, 0))), (⟨-1, 2, 2⟩, ((1, -1), (2, 0), (0, -2))), (⟨-1, 3, -1⟩, ((0, 0), (-1, -1), (0, 0))), (⟨-1, 3, 1⟩, ((0, 0), (1, -1), (0, 0))), (⟨0, -2, -1⟩, ((0, 0), (0, 0), (2, 0))), (⟨0, -2, 1⟩, ((0, 0), (0, 0), (-2, 0))), (⟨0, -1, -2⟩, ((0, 0), (0, 2), (0, 0))), (⟨0, -1, 2⟩, ((0, 0), (0, -2), (0, 0))), (⟨0, 1, -2⟩, ((0, 0), (0, 2), (0, 0))), (⟨0, 1, 2⟩, ((0, 0), (0, -2), (0, 0))), (⟨0, 2, -1⟩, ((0, 0), (0, 0), (-2, 0))), (⟨0, 2, 1⟩, ((0, 0), (0, 0), (2, 0))), (⟨1, -3, -1⟩, ((0, 0), (1, 1), (0, 0))), (⟨1, -3, 1⟩, ((0, 0), (-1, 1), (0, 0))), (⟨1, -2, -2⟩, ((1, 1), (2, 0), (0, 2))), (⟨1, -2, 0⟩, ((0, 2), (0, 0), (0, 0))), (⟨1, -2, 2⟩, ((-1, 1), (-2, 0), (0, -2))), (⟨1, -1, -3⟩, ((0, 0), (0, 0), (1, 1))), (⟨1, -1, -1⟩, ((1, -1), (-1, 1), (-1, 1))), (⟨1, -1, 1⟩, ((-1, -1), (1, 1), (-1, -1))), (⟨1, -1, 3⟩, ((0, 0), (0, 0), (1, -1))), (⟨1, 0, -2⟩, ((-2, 0), (0, 0), (0, 0))), (⟨1, 0, 2⟩, ((2, 0), (0, 0), (0, 0))), (⟨1, 1, -3⟩, ((0, 0), (0, 0), (-1, 1))), (⟨1, 1, -1⟩, ((-1, -1), (-1, -1), (1, 1))), (⟨1, 1, 1⟩, ((1, -1), (1, -1), (1, -1))), (⟨1, 1, 3⟩, ((0, 0), (0, 0), (-1, -1))), (⟨1, 2, -2⟩, ((1, -1), (-2, 0), (0, -2))), (⟨1, 2, 0⟩, ((0, -2), (0, 0), (0, 0))), (⟨1, 2, 2⟩, ((-1, -1), (2, 0), (0, 2))), (⟨1, 3, -1⟩, ((0, 0), (1, -1), (0, 0))), (⟨1, 3, 1⟩, ((0, 0), (-1, -1), (0, 0))), (⟨2, -2, -1⟩, ((-2, 0), (0, 2), (-1, -1))), (⟨2, -2, 1⟩, ((-2, 0), (0, -2), (1, -1))), (⟨2, -1, -2⟩, ((0, 2), (1, 1), (-2, 0))), (⟨2, -1, 0⟩, ((0, 0), (-2, 0), (0, 0))), (⟨2, -1, 2⟩, ((0, -2), (1, -1), (2, 0))), (⟨2, 0, -1⟩, ((0, 0), (0, 0), (0, -2))), (⟨2, 0, 1⟩, ((0, 0), (0, 0), (0, -2))), (⟨2, 1, -2⟩, ((0, -2), (-1, 1), (-2, 0))), (⟨2, 1, 0⟩, ((0, 0), (2, 0), (0, 0))), (⟨2, 1, 2⟩, ((0, 2), (-1, -1), (2, 0))), (⟨2, 2, -1⟩, ((2, 0), (0, -2), (1, -1))), (⟨2, 2, 1⟩, ((2, 0), (0, 2), (-1, -1))), (⟨3, -1, -1⟩, ((-1, -1), (0, 0), (0, 0))), (⟨3, -1, 1⟩, ((1, -1), (0, 0), (0, 0))), (⟨3, 1, -1⟩, ((1, -1), (0, 0), (0, 0))), (⟨3, 1, 1⟩, ((-1, -1), (0, 0), (0, 0)))],
  [(⟨-3, -2, 0⟩, ((0, 1), (0, -1), (-1, 0))), (⟨-3, 0, -2⟩, ((-1, 0), (0, 1), (1, 0))), (⟨-3, 0, 2⟩, ((1, 0), (0, 1), (1, 0))), (⟨-3, 2, 0⟩, ((0, -1), (0, -1), (-1, 0))), (⟨-2, -3, 0⟩, ((1, 0), (-1, 0), (0, 1))), (⟨-2, -2, -1⟩, ((0, 0), (0, 0), (1, -1))), (⟨-2, -2, 1⟩, ((0, 0), (0, 0), (-1, -1))), (⟨-2, -1, -2⟩, ((0, 0), (1, -1), (0, 0))), (⟨-2, -1, 0⟩, ((-1, 0), (1, 0), (0, 1))), (⟨-2, -1, 2⟩, ((0, 0), (1, 1), (0, 0))), (⟨-2, 0, -3⟩, ((0, -1), (-1, 0), (0, 1))), (⟨-2, 0, -1⟩, ((0, -1), (1, 0), (0, 1))), (⟨-2, 0, 1⟩, ((0, 1), (1, 0), (0, 1))), (⟨-2, 0, 3⟩, ((0, 1), (-1, 0), (0, 1))), (⟨-2, 1, -2⟩, ((0, 0), (-1, -1), (0, 0))), (⟨-2, 1, 0⟩, ((-1, 0), (-1, 0), (0, -1))), (⟨-2, 1, 2⟩, ((0, 0), (-1, 1), (0, 0))), (⟨-2, 2, -1⟩, ((0, 0), (0, 0), (-1, -1))), (⟨-2, 2, 1⟩, ((0, 0), (0, 0), (1, -1))), (⟨-2, 3, 0⟩, ((1, 0), (1, 0), (0, -1))), (⟨-1, -2, -2⟩, ((1, -1), (0, 0), (0, 0))), (⟨-1, -2, 0⟩, ((0, 1), (0, -1), (1, 0))), (⟨-1, -2, 2⟩, ((-1, -1), (0, 0), (0, 0))), (⟨-1, 0, -2⟩, ((1, 0), (0, 1), (-1, 0))), (⟨-1, 0, 2⟩, ((-1, 0), (0, 1), (-1, 0))), (⟨-1, 2, -2⟩, ((1, 1), (0, 0), (0, 0))), (⟨-1, 2, 0⟩, ((0, -1), (0, -1), (1, 0))), (⟨-1, 2, 2⟩, ((-1, 1), (0, 0), (0, 0))), (⟨0, -3, -2⟩, ((-1, 0), (0, 1), (0, -1))), (⟨0, -3, 2⟩, ((-1, 0), (0, -1), (0, -1))), (⟨0, -2, -3⟩, ((0, 1), (1, 0), (-1, 0))), (⟨0, -2, -1⟩, ((0, 1), (-1, 0), (1, 0))), (⟨0, -2, 1⟩, ((0, -1), (-1, 0), (-1, 0))), (⟨0, -2, 3⟩, ((0, -1), (1, 0), (1, 0))), (⟨0, -1, -2⟩, ((1, 0), (0, 1), (0, -1))), (⟨0, -1, 2⟩, ((1, 0), (0, -1), (0, -1))), (⟨0, 1, -2⟩, ((1, 0), (0, 1), (0, 1))), (⟨0, 1, 2⟩, ((1, 0), (0, -1), (0, 1))), (⟨0, 2, -3⟩, ((0, 1), (1, 0), (1, 0))), (⟨0, 2, -1⟩, ((0, 1), (-1, 0), (-1, 0))), (⟨0, 2, 1⟩, ((0, -1), (-1, 0), (1, 0))), (⟨0, 2, 3⟩, ((0, -1), (1, 0), (-1, 0))), (⟨0, 3, -2⟩, ((-1, 0), (0, 1), (0, 1))), (⟨0, 3, 2⟩, ((-1, 0), (0, -1), (0, 1))), (⟨1, -2, -2⟩, ((-1, -1), (0, 0), (0, 0))), (⟨1, -2, 0⟩, ((0, 1), (0, 1), (1, 0))), (⟨1, -2, 2⟩, ((1, -1), (0, 0), (0, 0))), (⟨1, 0, -2⟩, ((-1, 0), (0, -1), (-1, 0))), (⟨1, 0, 2⟩, ((1, 0), (0, -1), (-1, 0))), (⟨1, 2, -2⟩, ((-1, 1), (0, 0), (0, 0))), (⟨1, 2, 0⟩, ((0, -1), (0, 1), (1, 0))), (⟨1, 2, 2⟩, ((1, 1), (0, 0), (0, 0))), (⟨2, -3, 0⟩, ((1, 0), (1, 0), (0, 1))), (⟨2, -2, -1⟩, ((0, 0), (0, 0), (1, 1))), (⟨2, -2, 1⟩, ((0, 0), (0, 0), (-1, 1))), (⟨2, -1, -2⟩, ((0, 0), (-1, -1), (0, 0))), (⟨2, -1, 0⟩, ((-1, 0), (-1, 0), (0, 1))), (⟨2, -1, 2⟩, ((0, 0), (-1, 1), (0, 0))), (⟨2, 0, -3⟩, ((0, -1), (-1, 0), (0, -1))), (⟨2, 0, -1⟩, ((0, -1), (1, 0), (0, -1))), (⟨2, 0, 1⟩, ((0, 1), (1, 0), (0, -1))), (⟨2, 0, 3⟩, ((0, 1), (-1, 0), (0, -1))), (⟨2, 1, -2⟩, ((0, 0), (1, -1), (0, 0))), (⟨2, 1, 0⟩, ((-1, 0), (1, 0), (0, -1))), (⟨2, 1, 2⟩, ((0, 0), (1, 1), (0, 0))), (⟨2, 2, -1⟩, ((0, 0), (0, 0), (-1, 1))), (⟨2, 2, 1⟩, ((0, 0), (0, 0), (1, 1))), (⟨2, 3, 0⟩, ((1, 0), (-1, 0), (0, -1))), (⟨3, -2, 0⟩, ((0, 1), (0, 1), (-1, 0))), (⟨3, 0, -2⟩, ((1, 0), (0, -1), (1, 0))), (⟨3, 0, 2⟩, ((-1, 0), (0, -1), (1, 0))), (⟨3, 2, 0⟩, ((0, -1), (0, 1), (-1, 0)))],
  [(⟨-3, -2, 0⟩, ((0, 1), (0, 0), (0, 0))), (⟨-3, 0, -2⟩, ((-1, 0), (0, 0), (0, 0))), (⟨-3, 0, 2⟩, ((1, 0), (0, 0), (0, 0))), (⟨-3, 2, 0⟩, ((0, -1), (0, 0), (0, 0))), (⟨-2, -3, 0⟩, ((0, 0), (-1, 0), (0, 0))), (⟨-2, -2, -1⟩, ((-1, 0), (0, 1), (0, 0))), (⟨-2, -2, 1⟩, ((-1, 0), (0, -1), (0, 0))), (⟨-2, -1, -2⟩, ((0, 1), (0, 0), (-1, 0))), (⟨-2, -1, 0⟩, ((0, 0), (-1, 0), (0, 0))), (⟨-2, -1, 2⟩, ((0, -1), (0, 0), (1, 0))), (⟨-2, 0, -3⟩, ((0, 0), (0, 0), (0, 1))), (⟨-2, 0, -1⟩, ((0, 0), (0, 0), (0, -1))), (⟨-2, 0, 1⟩, ((0, 0), (0, 0), (0, -1))), (⟨-2, 0, 3⟩, ((0, 0), (0, 0), (0, 1))), (⟨-2, 1, -2⟩, ((0, -1), (0, 0), (-1, 0))), (⟨-2, 1, 0⟩, ((0, 0), (1, 0), (0, 0))), (⟨-2, 1, 2⟩, ((0, 1), (0, 0), (1, 0))), (⟨-2, 2, -1⟩, ((1, 0), (0, -1), (0, 0))), (⟨-2, 2, 1⟩, ((1, 0), (0, 1), (0, 0))), (⟨-2, 3, 0⟩, ((0, 0), (1, 0), (0, 0))), (⟨-1, -2, -2⟩, ((0, 0), (-1, 0), (0, 1))), (⟨-1, -2, 0⟩, ((0, -1), (0, 0), (0, 0))), (⟨-1, -2, 2⟩, ((0, 0), (1, 0), (0, -1))), (⟨-1, 0, -2⟩, ((-1, 0), (0, 0), (0, 0))), (⟨-1, 0, 2⟩, ((1, 0), (0, 0), (0, 0))), (⟨-1, 2, -2⟩, ((0, 0), (1, 0), (0, -1))), (⟨-1, 2, 0⟩, ((0, 1), (0, 0), (0, 0))), (⟨-1, 2, 2⟩, ((0, 0), (-1, 0), (0, 1))), (⟨0, -3, -2⟩, ((0, 0), (0, 1), (0, 0))), (⟨0, -3, 2⟩, ((0, 0), (0, -1), (0, 0))), (⟨0, -2, -3⟩, ((0, 0), (0, 0), (-1, 0))), (⟨0, -2, -1⟩, ((0, 0), (0, 0), (-1, 0))), (⟨0, -2, 1⟩, ((0, 0), (0, 0), (1, 0))), (⟨0, -2, 3⟩, ((0, 0), (0, 0), (1, 0))), (⟨0, -1, -2⟩, ((0, 0), (0, -1), (0, 0))), (⟨0, -1, 2⟩, ((0, 0), (0, 1), (0, 0))), (⟨0, 1, -2⟩, ((0, 0), (0, -1), (0, 0))), (⟨0, 1, 2⟩, ((0, 0), (0, 1), (0, 0))), (⟨0, 2, -3⟩, ((0, 0), (0, 0), (1, 0))), (⟨0, 2, -1⟩, ((0, 0), (0, 0), (1, 0))), (⟨0, 2, 1⟩, ((0, 0), (0, 0), (-1, 0))), (⟨0, 2, 3⟩, ((0, 0), (0, 0), (-1, 0))), (⟨0, 3, -2⟩, ((0, 0), (0, 1), (0, 0))), (⟨0, 3, 2⟩, ((0, 0), (0, -1), (0, 0))), (⟨1, -2, -2⟩, ((0, 0), (-1, 0), (0, -1))), (⟨1, -2, 0⟩, ((0, -1), (0, 0), (0, 0))), (⟨1, -2, 2⟩, ((0, 0), (1, 0), (0, 1))), (⟨1, 0, -2⟩, ((1, 0), (0, 0), (0, 0))), (⟨1, 0, 2⟩, ((-1, 0), (0, 0), (0, 0))), (⟨1, 2, -2⟩, ((0, 0), (1, 0), (0, 1))), (⟨1, 2, 0⟩, ((0, 1), (0, 0), (0, 0))), (⟨1, 2, 2⟩, ((0, 0), (-1, 0), (0, -1))), (⟨2, -3, 0⟩, ((0, 0), (1, 0), (0, 0))), (⟨2, -2, -1⟩, ((1, 0), (0, -1), (0, 0))), (⟨2, -2, 1⟩, ((1, 0), (0, 1), (0, 0))), (⟨2, -1, -2⟩, ((0, -1), (0, 0), (1, 0))), (⟨2, -1, 0⟩, ((0, 0), (1, 0), (0, 0))), (⟨2, -1, 2⟩, ((0, 1), (0, 0), (-1, 0))), (⟨2, 0, -3⟩, ((0, 0), (0, 0), (0, -1))), (⟨2, 0, -1⟩, ((0, 0), (0, 0), (0, 1))), (⟨2, 0, 1⟩, ((0, 0), (0, 0), (0, 1))), (⟨2, 0, 3⟩, ((0, 0), (0, 0), (0, -1))), (⟨2, 1, -2⟩, ((0, 1), (0, 0), (1, 0))), (⟨2, 1, 0⟩, ((0, 0), (-1, 0), (0, 0))), (⟨2, 1, 2⟩, ((0, -1), (0, 0), (-1, 0))), (⟨2, 2, -1⟩, ((-1, 0), (0, 1), (0, 0))), (⟨2, 2, 1⟩, ((-1, 0), (0, -1), (0, 0))), (⟨2, 3, 0⟩, ((0, 0), (-1, 0), (0, 0))), (⟨3, -2, 0⟩, ((0, 1), (0, 0), (0, 0))), (⟨3, 0, -2⟩, ((1, 0), (0, 0), (0, 0))), (⟨3, 0, 2⟩, ((-1, 0), (0, 0), (0, 0))), (⟨3, 2, 0⟩, ((0, -1), (0, 0), (0, 0)))],
  [(⟨-3, -1, 0⟩, ((1, 0), (1, 0), (0, 1))), (⟨-3, 0, -1⟩, ((1, 0), (0, -1), (1, 0))), (⟨-3, 0, 1⟩, ((1, 0), (0, 1), (-1, 0))), (⟨-3, 1, 0⟩, ((-1, 0), (1, 0), (0, 1))), (⟨-2, 0, 0⟩, ((0, 2), (0, 0), (0, 0))), (⟨-1, -3, 0⟩, ((1, 0), (1, 0), (0, -1))), (⟨-1, 0, -3⟩, ((1, 0), (0, 1), (1, 0))), (⟨-1, 0, 3⟩, ((1, 0), (0, -1), (-1, 0))), (⟨-1, 3, 0⟩, ((-1, 0), (1, 0), (0, -1))), (⟨0, -3, -1⟩, ((0, 1), (1, 0), (1, 0))), (⟨0, -3, 1⟩, ((0, 1), (-1, 0), (1, 0))), (⟨0, -2, 0⟩, ((0, 0), (0, 2), (0, 0))), (⟨0, -1, -3⟩, ((0, -1), (1, 0), (1, 0))), (⟨0, -1, 3⟩, ((0, -1), (-1, 0), (1, 0))), (⟨0, 0, -2⟩, ((0, 0), (0, 0), (0, 2))), (⟨0, 0, 2⟩, ((0, 0), (0, 0), (0, -2))), (⟨0, 1, -3⟩, ((0, 1), (-1, 0), (1, 0))), (⟨0, 1, 3⟩, ((0, 1), (1, 0), (1, 0))), (⟨0, 2, 0⟩, ((0, 0), (0, -2), (0, 0))), (⟨0, 3, -1⟩, ((0, -1), (-1, 0), (1, 0))), (⟨0, 3, 1⟩, ((0, -1), (1, 0), (1, 0))), (⟨1, -3, 0⟩, ((-1, 0), (1, 0), (0, 1))), (⟨1, 0, -3⟩, ((1, 0), (0, 1), (-1, 0))), (⟨1, 0, 3⟩, ((1, 0), (0, -1), (1, 0))), (⟨1, 3, 0⟩, ((1, 0), (1, 0), (0, 1))), (⟨2, 0, 0⟩, ((0, -2), (0, 0), (0, 0))), (⟨3, -1, 0⟩, ((-1, 0), (1, 0), (0, -1))), (⟨3, 0, -1⟩, ((1, 0), (0, -1), (-1, 0))), (⟨3, 0, 1⟩, ((1, 0), (0, 1), (1, 0))), (⟨3, 1, 0⟩, ((1, 0), (1, 0), (0, -1)))],
  [(⟨-3, -2, -1⟩, ((1, 1), (-1, -1), (-1, 1))), (⟨-3, -2, 1⟩, ((1, -1), (-1, 1), (1, 1))), (⟨-3, -1, -2⟩, ((-1, 1), (1, 1), (1, -1))), (⟨-3, -1, 2⟩, ((-1, -1), (1, -1), (-1, -1))), (⟨-3, 1, -2⟩, ((1, 1), (1, -1), (-1, -1))), (⟨-3, 1, 2⟩, ((1, -1), (1, 1), (1, -1))), (⟨-3, 2, -1⟩, ((1, -1), (1, -1), (-1, -1))), (⟨-3, 2, 1⟩, ((1, 1), (1, 1), (1, -1))), (⟨-2, -3, -1⟩, ((1, -1), (-1, 1), (1, 1))), (⟨-2, -3, 1⟩, ((-1, -1), (1, 1), (1, -1))), (⟨-2, -2, -2⟩, ((0, -2), (0, -2), (0, -2))), (⟨-2, -2, 0⟩, ((0, 0), (0, 0), (-4, 0))), (⟨-2, -2, 2⟩, ((0, -2), (0, -2), (0, 2))), (⟨-2, -1, -3⟩, ((-1, -1), (-1, 1), (1, 1))), (⟨-2, -1, -1⟩, ((-2, 0), (2, -2), (2, 2))), (⟨-2, -1, 1⟩, ((2, 0), (-2, -2), (2, -2))), (⟨-2, -1, 3⟩, ((1, -1), (1, 1), (1, -1))), (⟨-2, 0, -2⟩, ((0, 0), (-4, 0), (0, 0))), (⟨-2, 0, 2⟩, ((0, 0), (4, 0), (0, 0))), (⟨-2, 1, -3⟩, ((-1, 1), (1, 1), (1, -1))), (⟨-2, 1, -1⟩, ((-2, 0), (-2, -2), (2, -2))), (⟨-2, 1, 1⟩, ((2, 0), (2, -2), (2, 2))), (⟨-2, 1, 3⟩, ((1, 1), (-1, 1), (1, 1))), (⟨-2, 2, -2⟩, ((0, -2), (0, 2), (0, -2))), (⟨-2, 2, 0⟩, ((0, 0), (0, 0), (4, 0))), (⟨-2, 2, 2⟩, ((0, -2), (0, 2), (0, 2))), (⟨-2, 3, -1⟩, ((1, 1), (1, 1), (1, -1))), (⟨-2, 3, 1⟩, ((-1, 1), (-1, 1), (1, 1))), (⟨-1, -3, -2⟩, ((-1, 1), (1, 1), (-1, -1))), (⟨-1, -3, 2⟩, ((-1, -1), (1, -1), (1, -1))), (⟨-1, -2, -3⟩, ((1, 1), (1, -1), (-1, 1))), (⟨-1, -2, -1⟩, ((2, 2), (-2, 0), (2, -2))), (⟨-1, -2, 1⟩, ((2, -2), (-2, 0), (-2, -2))), (⟨-1, -2, 3⟩, ((1, -1), (1, 1), (1, 1))), (⟨-1, -1, -2⟩, ((2, -2), (2, 2), (-2, 0))), (⟨-1, -1, 2⟩, ((2, 2), (2, -2), (2, 0))), (⟨-1, 1, -2⟩, ((-2, -2), (2, -2), (2, 0))), (⟨-1, 1, 2⟩, ((-2, 2), (2, 2), (-2, 0))), (⟨-1, 2, -3⟩, ((1, -1), (-1, -1), (-1, -1))), (⟨-1, 2, -1⟩, ((2, -2), (2, 0), (2, 2))), (⟨-1, 2, 1⟩, ((2, 2), (2, 0), (-2, 2))), (⟨-1, 2, 3⟩, ((1, 1), (-1, 1), (1, -1))), (⟨-1, 3, -2⟩, ((1, 1), (1, -1), (1, -1))), (⟨-1, 3, 2⟩, ((1, -1), (1, 1), (-1, -1))), (⟨0, -2, -2⟩, ((-4, 0), (0, 0), (0, 0))), (⟨0, -2, 2⟩, ((4, 0), (0, 0), (0, 0))), (⟨0, 2, -2⟩, ((4, 0), (0, 0), (0, 0))), (⟨0, 2, 2⟩, ((-4, 0), (0, 0), (0, 0))), (⟨1, -3, -2⟩, ((1, 1), (1, -1), (-1, 1))), (⟨1, -3, 2⟩, ((1, -1), (1, 1), (1, 1))), (⟨1, -2, -3⟩, ((1, -1), (-1, -1), (1, 1))), (⟨1, -2, -1⟩, ((2, -2), (2, 0), (-2, -2))), (⟨1, -2, 1⟩, ((2, 2), (2, 0), (2, -2))), (⟨1, -2, 3⟩, ((1, 1), (-1, 1), (-1, 1))), (⟨1, -1, -2⟩, ((-2, -2), (2, -2), (-2, 0))), (⟨1, -1, 2⟩, ((-2, 2), (2, 2), (2, 0))), (⟨1, 1, -2⟩, ((2, -2), (2, 2), (2, 0))), (⟨1, 1, 2⟩, ((2, 2), (2, -2), (-2, 0))), (⟨1, 2, -3⟩, ((1, 1), (1, -1), (1, -1))), (⟨1, 2, -1⟩, ((2, 2), (-2, 0), (-2, 2))), (⟨1, 2, 1⟩, ((2, -2), (-2, 0), (2, 2))), (⟨1, 2, 3⟩, ((1, -1), (1, 1), (-1, -1))), (⟨1, 3, -2⟩, ((-1, 1), (1, 1), (1, 1))), (⟨1, 3, 2⟩, ((-1, -1), (1, -1), (-1, 1))), (⟨2, -3, -1⟩, ((-1, -1), (-1, -1), (1, -1))), (⟨2, -3, 1⟩, ((1, -1), (1, -1), (1, 1))), (⟨2, -2, -2⟩, ((0, 2), (0, -2), (0, -2))), (⟨2, -2, 0⟩, ((0, 0), (0, 0), (4, 0))), (⟨2, -2, 2⟩, ((0, 2), (0, -2), (0, 2))), (⟨2, -1, -3⟩, ((1, -1), (-1, -1), (1, -1))), (⟨2, -1, -1⟩, ((2, 0), (2, 2), (2, -2))), (⟨2, -1, 1⟩, ((-2, 0), (-2, 2), (2, 2))), (⟨2, -1, 3⟩, ((-1, -1), (1, -1), (1, 1))), (⟨2, 0, -2⟩, ((0, 0), (4, 0), (0, 0))), (⟨2, 0, 2⟩, ((0, 0), (-4, 0), (0, 0))), (⟨2, 1, -3⟩, ((1, 1), (1, -1), (1, 1))), (⟨2, 1, -1⟩, ((2, 0), (-2, 2), (2, 2))), (⟨2, 1, 1⟩, ((-2, 0), (2, 2), (2, -2))), (⟨2, 1, 3⟩, ((-1, 1), (-1, -1), (1, -1))), (⟨2, 2, -2⟩, ((0, 2), (0, 2), (0, -2))), (⟨2, 2, 0⟩, ((0, 0), (0, 0), (-4, 0))), (⟨2, 2, 2⟩, ((0, 2), (0, 2), (0, 2))), (⟨2, 3, -1⟩, ((-1, 1), (1, -1), (1, 1))), (⟨2, 3, 1⟩, ((1, 1), (-1, -1), (1, -1))), (⟨3, -2, -1⟩, ((1, -1), (1, -1), (1, 1))), (⟨3, -2, 1⟩, ((1, 1), (1, 1), (-1, 1))), (⟨3, -1, -2⟩, ((1, 1), (1, -1), (1, 1))), (⟨3, -1, 2⟩, ((1, -1), (1, 1), (-1, 1))), (⟨3, 1, -2⟩, ((-1, 1), (1, 1), (-1, 1))), (⟨3, 1, 2⟩, ((-1, -1), (1, -1), (1, 1))), (⟨3, 2, -1⟩, ((1, 1), (-1, -1), (1, -1))), (⟨3, 2, 1⟩, ((1, -1), (-1, 1), (-1, -1)))],
  [(⟨-3, -2, -1⟩, ((5, 3), (1, -1), (-1, -1))), (⟨-3, -2, 1⟩, ((5, -3), (1, 1), (1, -1))), (⟨-3, -1, -2⟩, ((-5, 3), (1, -1), (-1, -1))), (⟨-3, -1, 2⟩, ((-5, -3), (1, 1), (1, -1))), (⟨-3, 1, -2⟩, ((5, 3), (1, 1), (1, -1))), (⟨-3, 1, 2⟩, ((5, -3), (1, -1), (-1, -1))), (⟨-3, 2, -1⟩, ((5, -3), (-1, -1), (-1, 1))), (⟨-3, 2, 1⟩, ((5, 3), (-1, 1), (1, 1))), (⟨-2, -3, -1⟩, ((-1, -1), (-5, 3), (1, -1))), (⟨-2, -3, 1⟩, ((1, -1), (5, 3), (1, 1))), (⟨-2, -2, -2⟩, ((0, 6), (0, 6), (0, 6))), (⟨-2, -2, 0⟩, ((0, 8), (0, -8), (4, 0))), (⟨-2, -2, 2⟩, ((0, 6), (0, 6), (0, -6))), (⟨-2, -1, -3⟩, ((1, -1), (-1, -1), (5, 3))), (⟨-2, -1, -1⟩, ((2, 0), (-2, 6), (-2, -6))), (⟨-2, -1, 1⟩, ((-2, 0), (2, 6), (-2, 6))), (⟨-2, -1, 3⟩, ((-1, -1), (1, -1), (5, -3))), (⟨-2, 0, -2⟩, ((0, -8), (4, 0), (0, 8))), (⟨-2, 0, 2⟩, ((0, -8), (-4, 0), (0, -8))), (⟨-2, 1, -3⟩, ((1, 1), (1, -1), (5, -3))), (⟨-2, 1, -1⟩, ((2, 0), (2, 6), (-2, 6))), (⟨-2, 1, 1⟩, ((-2, 0), (-2, 6), (-2, -6))), (⟨-2, 1, 3⟩, ((-1, 1), (-1, -1), (5, 3))), (⟨-2, 2, -2⟩, ((0, 6), (0, -6), (0, 6))), (⟨-2, 2, 0⟩, ((0, 8), (0, 8), (-4, 0))), (⟨-2, 2, 2⟩, ((0, 6), (0, -6), (0, -6))), (⟨-2, 3, -1⟩, ((-1, 1), (5, 3), (1, 1))), (⟨-2, 3, 1⟩, ((1, 1), (-5, 3), (1, -1))), (⟨-1, -3, -2⟩, ((-1, -1), (5, 3), (1, -1))), (⟨-1, -3, 2⟩, ((-1, 1), (5, -3), (-1, -1))), (⟨-1, -2, -3⟩, ((1, -1), (-1, -1), (-5, 3))), (⟨-1, -2, -1⟩, ((-2, -6), (2, 0), (-2, 6))), (⟨-1, -2, 1⟩, ((-2, 6), (2, 0), (2, 6))), (⟨-1, -2, 3⟩, ((1, 1), (-1, 1), (5, 3))), (⟨-1, -1, -2⟩, ((-2, 6), (-2, -6), (2, 0))), (⟨-1, -1, 2⟩, ((-2, -6), (-2, 6), (-2, 0))), (⟨-1, 1, -2⟩, ((2, 6), (-2, 6), (-2, 0))), (⟨-1, 1, 2⟩, ((2, -6), (-2, -6), (2, 0))), (⟨-1, 2, -3⟩, ((1, 1), (1, -1), (-5, -3))), (⟨-1, 2, -1⟩, ((-2, 6), (-2, 0), (-2, -6))), (⟨-1, 2, 1⟩, ((-2, -6), (-2, 0), (2, -6))), (⟨-1, 2, 3⟩, ((1, -1), (1, 1), (5, -3))), (⟨-1, 3, -2⟩, ((1, -1), (5, -3), (-1, -1))), (⟨-1, 3, 2⟩, ((1, 1), (5, 3), (1, -1))), (⟨0, -2, -2⟩, ((4, 0), (0, 8), (0, -8))), (⟨0, -2, 2⟩, ((-4, 0), (0, 8), (0, 8))), (⟨0, 2, -2⟩, ((-4, 0), (0, -8), (0, -8))), (⟨0, 2, 2⟩, ((4, 0), (0, -8), (0, 8))), (⟨1, -3, -2⟩, ((1, -1), (5, -3), (1, 1))), (⟨1, -3, 2⟩, ((1, 1), (5, 3), (-1, 1))), (⟨1, -2, -3⟩, ((1, 1), (1, -1), (5, 3))), (⟨1, -2, -1⟩, ((-2, 6), (-2, 0), (2, 6))), (⟨1, -2, 1⟩, ((-2, -6), (-2, 0), (-2, 6))), (⟨1, -2, 3⟩, ((1, -1), (1, 1), (-5, 3))), (⟨1, -1, -2⟩, ((2, 6), (-2, 6), (2, 0))), (⟨1, -1, 2⟩, ((2, -6), (-2, -6), (-2, 0))), (⟨1, 1, -2⟩, ((-2, 6), (-2, -6), (-2, 0))), (⟨1, 1, 2⟩, ((-2, -6), (-2, 6), (2, 0))), (⟨1, 2, -3⟩, ((1, -1), (-1, -1), (5, -3))), (⟨1, 2, -1⟩, ((-2, -6), (2, 0), (2, -6))), (⟨1, 2, 1⟩, ((-2, 6), (2, 0), (-2, -6))), (⟨1, 2, 3⟩, ((1, 1), (-1, 1), (-5, -3))), (⟨1, 3, -2⟩, ((-1, -1), (5, 3), (-1, 1))), (⟨1, 3, 2⟩, ((-1, 1), (5, -3), (1, 1))), (⟨2, -3, -1⟩, ((1, -1), (-5, -3), (1, 1))), (⟨2, -3, 1⟩, ((-1, -1), (5, -3), (1, -1))), (⟨2, -2, -2⟩, ((0, -6), (0, 6), (0, 6))), (⟨2, -2, 0⟩, ((0, -8), (0, -8), (-4, 0))), (⟨2, -2, 2⟩, ((0, -6), (0, 6), (0, -6))), (⟨2, -1, -3⟩, ((-1, -1), (-1, 1), (5, -3))), (⟨2, -1, -1⟩, ((-2, 0), (-2, -6), (-2, 6))), (⟨2, -1, 1⟩, ((2, 0), (2, -6), (-2, -6))), (⟨2, -1, 3⟩, ((1, -1), (1, 1), (5, 3))), (⟨2, 0, -2⟩, ((0, 8), (-4, 0), (0, 8))), (⟨2, 0, 2⟩, ((0, 8), (4, 0), (0, -8))), (⟨2, 1, -3⟩, ((-1, 1), (1, 1), (5, 3))), (⟨2, 1, -1⟩, ((-2, 0), (2, -6), (-2, -6))), (⟨2, 1, 1⟩, ((2, 0), (-2, -6), (-2, 6))), (⟨2, 1, 3⟩, ((1, 1), (-1, 1), (5, -3))), (⟨2, 2, -2⟩, ((0, -6), (0, -6), (0, 6))), (⟨2, 2, 0⟩, ((0, -8), (0, 8), (4, 0))), (⟨2, 2, 2⟩, ((0, -6), (0, -6), (0, -6))), (⟨2, 3, -1⟩, ((1, 1), (5, -3), (1, -1))), (⟨2, 3, 1⟩, ((-1, 1), (-5, -3), (1, 1))), (⟨3, -2, -1⟩, ((5, -3), (-1, -1), (1, -1))), (⟨3, -2, 1⟩, ((5, 3), (-1, 1), (-1, -1))), (⟨3, -1, -2⟩, ((5, 3), (1, 1), (-1, 1))), (⟨3, -1, 2⟩, ((5, -3), (1, -1), (1, 1))), (⟨3, 1, -2⟩, ((-5, 3), (1, -1), (1, 1))), (⟨3, 1, 2⟩, ((-5, -3), (1, 1), (-1, 1))), (⟨3, 2, -1⟩, ((5, 3), (1, -1), (1, 1))), (⟨3, 2, 1⟩, ((5, -3), (1, 1), (-1, 1)))],
  [(⟨-4, -1, 0⟩, ((3, 0), (-1, 0), (0, 1))), (⟨-4, 0, -1⟩, ((0, -3), (-1, 0), (0, 1))), (⟨-4, 0, 1⟩, ((0, 3), (-1, 0), (0, 1))), (⟨-4, 1, 0⟩, ((3, 0), (1, 0), (0, -1))), (⟨-3, -2, 0⟩, ((0, -3), (0, 1), (3, 0))), (⟨-3, -1, -1⟩, ((0, 0), (3, 1), (-1, -3))), (⟨-3, -1, 1⟩, ((0, 0), (-3, 1), (-1, 3))), (⟨-3, 0, -2⟩, ((3, 0), (0, -3), (-1, 0))), (⟨-3, 0, 0⟩, ((0, 0), (0, 4), (4, 0))), (⟨-3, 0, 2⟩, ((-3, 0), (0, -3), (-1, 0))), (⟨-3, 1, -1⟩, ((0, 0), (3, -1), (1, -3))), (⟨-3, 1, 1⟩, ((0, 0), (-3, -1), (1, 3))), (⟨-3, 2, 0⟩, ((0, 3), (0, 1), (3, 0))), (⟨-2, -3, 0⟩, ((-1, 0), (3, 0), (0, -3))), (⟨-2, -1, 0⟩, ((3, 0), (-1, 0), (0, -1))), (⟨-2, 0, -3⟩, ((0, 1), (3, 0), (0, -3))), (⟨-2, 0, -1⟩, ((0, 3), (-1, 0), (0, -1))), (⟨-2, 0, 1⟩, ((0, -3), (-1, 0), (0, -1))), (⟨-2, 0, 3⟩, ((0, -1), (3, 0), (0, -3))), (⟨-2, 1, 0⟩, ((3, 0), (1, 0), (0, 1))), (⟨-2, 3, 0⟩, ((-1, 0), (-3, 0), (0, 3))), (⟨-1, -4, 0⟩, ((0, 1), (0, -3), (-1, 0))), (⟨-1, -3, -1⟩, ((-1, -3), (0, 0), (3, 1))), (⟨-1, -3, 1⟩, ((1, -3), (0, 0), (3, -1))), (⟨-1, -2, 0⟩, ((0, -1), (0, 3), (-1, 0))), (⟨-1, -1, -3⟩, ((3, 1), (-1, -3), (0, 0))), (⟨-1, -1, 3⟩, ((-3, 1), (1, -3), (0, 0))), (⟨-1, 0, -4⟩, ((-1, 0), (0, 1), (3, 0))), (⟨-1, 0, -2⟩, ((-1, 0), (0, -1), (3, 0))), (⟨-1, 0, 2⟩, ((1, 0), (0, -1), (3, 0))), (⟨-1, 0, 4⟩, ((1, 0), (0, 1), (3, 0))), (⟨-1, 1, -3⟩, ((-3, 1), (-1, 3), (0, 0))), (⟨-1, 1, 3⟩, ((3, 1), (1, 3), (0, 0))), (⟨-1, 2, 0⟩, ((0, 1), (0, 3), (-1, 0))), (⟨-1, 3, -1⟩, ((1, -3), (0, 0), (-3, 1))), (⟨-1, 3, 1⟩, ((-1, -3), (0, 0), (-3, -1))), (⟨-1, 4, 0⟩, ((0, -1), (0, -3), (-1, 0))), (⟨0, -4, -1⟩, ((0, 1), (3, 0), (-1, 0))), (⟨0, -4, 1⟩, ((0, -1), (3, 0), (1, 0))), (⟨0, -3, -2⟩, ((3, 0), (0, -3), (0, 1))), (⟨0, -3, 0⟩, ((4, 0), (0, 0), (0, 4))), (⟨0, -3, 2⟩, ((3, 0), (0, 3), (0, 1))), (⟨0, -2, -3⟩, ((0, -3), (-1, 0), (3, 0))), (⟨0, -2, -1⟩, ((0, -1), (3, 0), (-1, 0))), (⟨0, -2, 1⟩, ((0, 1), (3, 0), (1, 0))), (⟨0, -2, 3⟩, ((0, 3), (-1, 0), (-3, 0))), (⟨0, -1, -4⟩, ((-1, 0), (0, 1), (0, -3))), (⟨0, -1, -2⟩, ((-1, 0), (0, -1), (0, 3))), (⟨0, -1, 2⟩, ((-1, 0), (0, 1), (0, 3))), (⟨0, -1, 4⟩, ((-1, 0), (0, -1), (0, -3))), (⟨0, 0, -3⟩, ((0, 4), (4, 0), (0, 0))), (⟨0, 0, 3⟩, ((0, -4), (4, 0), (0, 0))), (⟨0, 1, -4⟩, ((-1, 0), (0, 1), (0, 3))), (⟨0, 1, -2⟩, ((-1, 0), (0, -1), (0, -3))), (⟨0, 1, 2⟩, ((-1, 0), (0, 1), (0, -3))), (⟨0, 1, 4⟩, ((-1, 0), (0, -1), (0, 3))), (⟨0, 2, -3⟩, ((0, -3), (-1, 0), (-3, 0))), (⟨0, 2, -1⟩, ((0, -1), (3, 0), (1, 0))), (⟨0, 2, 1⟩, ((0, 1), (3, 0), (-1, 0))), (⟨0, 2, 3⟩, ((0, 3), (-1, 0), (3, 0))), (⟨0, 3, -2⟩, ((3, 0), (0, -3), (0, -1))), (⟨0, 3, 0⟩, ((4, 0), (0, 0), (0, -4))), (⟨0, 3, 2⟩, ((3, 0), (0, 3), (0, -1))), (⟨0, 4, -1⟩, ((0, 1), (3, 0), (1, 0))), (⟨0, 4, 1⟩, ((0, -1), (3, 0), (-1, 0))), (⟨1, -4, 0⟩, ((0, 1), (0, 3), (-1, 0))), (⟨1, -3, -1⟩, ((-1, 3), (0, 0), (-3, 1))), (⟨1, -3, 1⟩, ((1, 3), (0, 0), (-3, -1))), (⟨1, -2, 0⟩, ((0, -1), (0, -3), (-1, 0))), (⟨1, -1, -3⟩, ((3, -1), (1, -3), (0, 0))), (⟨1, -1, 3⟩, ((-3, -1), (-1, -3), (0, 0))), (⟨1, 0, -4⟩, ((1, 0), (0, -1), (3, 0))), (⟨1, 0, -2⟩, ((1, 0), (0, 1), (3, 0))), (⟨1, 0, 2⟩, ((-1, 0), (0, 1), (3, 0))), (⟨1, 0, 4⟩, ((-1, 0), (0, -1), (3, 0))), (⟨1, 1, -3⟩, ((-3, -1), (1, 3), (0, 0))), (⟨1, 1, 3⟩, ((3, -1), (-1, 3), (0, 0))), (⟨1, 2, 0⟩, ((0, 1), (0, -3), (-1, 0))), (⟨1, 3, -1⟩, ((1, 3), (0, 0), (3, 1))), (⟨1, 3, 1⟩, ((-1, 3), (0, 0), (3, -1))), (⟨1, 4, 0⟩, ((0, -1), (0, 3), (-1, 0))), (⟨2, -3, 0⟩, ((-1, 0), (-3, 0), (0, -3))), (⟨2, -1, 0⟩, ((3, 0), (1, 0), (0, -1))), (⟨2, 0, -3⟩, ((0, 1), (3, 0), (0, 3))), (⟨2, 0, -1⟩, ((0, 3), (-1, 0), (0, 1))), (⟨2, 0, 1⟩, ((0, -3), (-1, 0), (0, 1))), (⟨2, 0, 3⟩, ((0, -1), (3, 0), (0, 3))), (⟨2, 1, 0⟩, ((3, 0), (-1, 0), (0, 1))), (⟨2, 3, 0⟩, ((-1, 0), (3, 0), (0, 3))), (⟨3, -2, 0⟩, ((0, -3), (0, -1), (3, 0))), (⟨3, -1, -1⟩, ((0, 0), (-3, 1), (1, -3))), (⟨3, -1, 1⟩, ((0, 0), (3, 1), (1, 3))), (⟨3, 0, -2⟩, ((-3, 0), (0, 3), (-1, 0))), (⟨3, 0, 0⟩, ((0, 0), (0, -4), (4, 0))), (⟨3, 0, 2⟩, ((3, 0), (0, 3), (-1, 0))), (⟨3, 1, -1⟩, ((0, 0), (-3, -1), (-1, -3))), (⟨3, 1, 1⟩, ((0, 0), (3, -1), (-1, 3))), (⟨3, 2, 0⟩, ((0, 3), (0, -1), (3, 0))), (⟨4, -1, 0⟩, ((3, 0), (1, 0), (0, 1))), (⟨4, 0, -1⟩, ((0, -3), (-1, 0), (0, -1))), (⟨4, 0, 1⟩, ((0, 3), (-1, 0), (0, -1))), (⟨4, 1, 0⟩, ((3, 0), (-1, 0), (0, -1)))],
  [(⟨-4, -1, 0⟩, ((-1, 0), (0, 0), (0, 0))), (⟨-4, 0, -1⟩, ((0, 1), (0, 0), (0, 0))), (⟨-4, 0, 1⟩, ((0, -1), (0, 0), (0, 0))), (⟨-4, 1, 0⟩, ((-1, 0), (0, 0), (0, 0))), (⟨-3, -2, 0⟩, ((0, 0), (0, -1), (0, 0))), (⟨-3, -1, -1⟩, ((1, -1), (-1, 0), (0, 1))), (⟨-3, -1, 1⟩, ((-1, -1), (1, 0), (0, -1))), (⟨-3, 0, -2⟩, ((0, 0), (0, 0), (1, 0))), (⟨-3, 0, 0⟩, ((0, 0), (0, -2), (-2, 0))), (⟨-3, 0, 2⟩, ((0, 0), (0, 0), (1, 0))), (⟨-3, 1, -1⟩, ((-1, -1), (-1, 0), (0, 1))), (⟨-3, 1, 1⟩, ((1, -1), (1, 0), (0, -1))), (⟨-3, 2, 0⟩, ((0, 0), (0, -1), (0, 0))), (⟨-2, -3, 0⟩, ((1, 0), (0, 0), (0, 0))), (⟨-2, -1, 0⟩, ((1, 0), (0, 0), (0, 0))), (⟨-2, 0, -3⟩, ((0, -1), (0, 0), (0, 0))), (⟨-2, 0, -1⟩, ((0, 1), (0, 0), (0, 0))), (⟨-2, 0, 1⟩, ((0, -1), (0, 0), (0, 0))), (⟨-2, 0, 3⟩, ((0, 1), (0, 0), (0, 0))), (⟨-2, 1, 0⟩, ((1, 0), (0, 0), (0, 0))), (⟨-2, 3, 0⟩, ((1, 0), (0, 0), (0, 0))), (⟨-1, -4, 0⟩, ((0, 0), (0, 1), (0, 0))), (⟨-1, -3, -1⟩, ((0, 1), (1, -1), (-1, 0))), (⟨-1, -3, 1⟩, ((0, 1), (-1, -1), (-1, 0))), (⟨-1, -2, 0⟩, ((0, 0), (0, 1), (0, 0))), (⟨-1, -1, -3⟩, ((-1, 0), (0, 1), (1, -1))), (⟨-1, -1, 3⟩, ((1, 0), (0, 1), (1, 1))), (⟨-1, 0, -4⟩, ((0, 0), (0, 0), (-1, 0))), (⟨-1, 0, -2⟩, ((0, 0), (0, 0), (1, 0))), (⟨-1, 0, 2⟩, ((0, 0), (0, 0), (1, 0))), (⟨-1, 0, 4⟩, ((0, 0), (0, 0), (-1, 0))), (⟨-1, 1, -3⟩, ((1, 0), (0, -1), (-1, -1))), (⟨-1, 1, 3⟩, ((-1, 0), (0, -1), (-1, 1))), (⟨-1, 2, 0⟩, ((0, 0), (0, 1), (0, 0))), (⟨-1, 3, -1⟩, ((0, 1), (1, 1), (1, 0))), (⟨-1, 3, 1⟩, ((0, 1), (-1, 1), (1, 0))), (⟨-1, 4, 0⟩, ((0, 0), (0, 1), (0, 0))), (⟨0, -4, -1⟩, ((0, 0), (-1, 0), (0, 0))), (⟨0, -4, 1⟩, ((0, 0), (-1, 0), (0, 0))), (⟨0, -3, -2⟩, ((0, 0), (0, 0), (0, -1))), (⟨0, -3, 0⟩, ((-2, 0), (0, 0), (0, -2))), (⟨0, -3, 2⟩, ((0, 0), (0, 0), (0, -1))), (⟨0, -2, -3⟩, ((0, 0), (1, 0), (0, 0))), (⟨0, -2, -1⟩, ((0, 0), (1, 0), (0, 0))), (⟨0, -2, 1⟩, ((0, 0), (1, 0), (0, 0))), (⟨0, -2, 3⟩, ((0, 0), (1, 0), (0, 0))), (⟨0, -1, -4⟩, ((0, 0), (0, 0), (0, 1))), (⟨0, -1, -2⟩, ((0, 0), (0, 0), (0, 1))), (⟨0, -1, 2⟩, ((0, 0), (0, 0), (0, 1))), (⟨0, -1, 4⟩, ((0, 0), (0, 0), (0, 1))), (⟨0, 0, -3⟩, ((0, -2), (-2, 0), (0, 0))), (⟨0, 0, 3⟩, ((0, 2), (-2, 0), (0, 0))), (⟨0, 1, -4⟩, ((0, 0), (0, 0), (0, -1))), (⟨0, 1, -2⟩, ((0, 0), (0, 0), (0, -1))), (⟨0, 1, 2⟩, ((0, 0), (0, 0), (0, -1))), (⟨0, 1, 4⟩, ((0, 0), (0, 0), (0, -1))), (⟨0, 2, -3⟩, ((0, 0), (1, 0), (0, 0))), (⟨0, 2, -1⟩, ((0, 0), (1, 0), (0, 0))), (⟨0, 2, 1⟩, ((0, 0), (1, 0), (0, 0))), (⟨0, 2, 3⟩, ((0, 0), (1, 0), (0, 0))), (⟨0, 3, -2⟩, ((0, 0), (0, 0), (0, 1))), (⟨0, 3, 0⟩, ((-2, 0), (0, 0), (0, 2))), (⟨0, 3, 2⟩, ((0, 0), (0, 0), (0, 1))), (⟨0, 4, -1⟩, ((0, 0), (-1, 0), (0, 0))), (⟨0, 4, 1⟩, ((0, 0), (-1, 0), (0, 0))), (⟨1, -4, 0⟩, ((0, 0), (0, -1), (0, 0))), (⟨1, -3, -1⟩, ((0, -1), (-1, -1), (1, 0))), (⟨1, -3, 1⟩, ((0, -1), (1, -1), (1, 0))), (⟨1, -2, 0⟩, ((0, 0), (0, -1), (0, 0))), (⟨1, -1, -3⟩, ((-1, 0), (0, 1), (-1, -1))), (⟨1, -1, 3⟩, ((1, 0), (0, 1), (-1, 1))), (⟨1, 0, -4⟩, ((0, 0), (0, 0), (-1, 0))), (⟨1, 0, -2⟩, ((0, 0), (0, 0), (1, 0))), (⟨1, 0, 2⟩, ((0, 0), (0, 0), (1, 0))), (⟨1, 0, 4⟩, ((0, 0), (0, 0), (-1, 0))), (⟨1, 1, -3⟩, ((1, 0), (0, -1), (1, -1))), (⟨1, 1, 3⟩, ((-1, 0), (0, -1), (1, 1))), (⟨1, 2, 0⟩, ((0, 0), (0, -1), (0, 0))), (⟨1, 3, -1⟩, ((0, -1), (-1, 1), (-1, 0))), (⟨1, 3, 1⟩, ((0, -1), (1, 1), (-1, 0))), (⟨1, 4, 0⟩, ((0, 0), (0, -1), (0, 0))), (⟨2, -3, 0⟩, ((1, 0), (0, 0), (0, 0))), (⟨2, -1, 0⟩, ((1, 0), (0, 0), (0, 0))), (⟨2, 0, -3⟩, ((0, -1), (0, 0), (0, 0))), (⟨2, 0, -1⟩, ((0, 1), (0, 0), (0, 0))), (⟨2, 0, 1⟩, ((0, -1), (0, 0), (0, 0))), (⟨2, 0, 3⟩, ((0, 1), (0, 0), (0, 0))), (⟨2, 1, 0⟩, ((1, 0), (0, 0), (0, 0))), (⟨2, 3, 0⟩, ((1, 0), (0, 0), (0, 0))), (⟨3, -2, 0⟩, ((0, 0), (0, 1), (0, 0))), (⟨3, -1, -1⟩, ((1, 1), (1, 0), (0, 1))), (⟨3, -1, 1⟩, ((-1, 1), (-1, 0), (0, -1))), (⟨3, 0, -2⟩, ((0, 0), (0, 0), (1, 0))), (⟨3, 0, 0⟩, ((0, 0), (0, 2), (-2, 0))), (⟨3, 0, 2⟩, ((0, 0), (0, 0), (1, 0))), (⟨3, 1, -1⟩, ((-1, 1), (1, 0), (0, 1))), (⟨3, 1, 1⟩, ((1, 1), (-1, 0), (0, -1))), (⟨3, 2, 0⟩, ((0, 0), (0, 1), (0, 0))), (⟨4, -1, 0⟩, ((-1, 0), (0, 0), (0, 0))), (⟨4, 0, -1⟩, ((0, 1), (0, 0), (0, 0))), (⟨4, 0, 1⟩, ((0, -1), (0, 0), (0, 0))), (⟨4, 1, 0⟩, ((-1, 0), (0, 0), (0, 0)))]
]
def a2_10_pws : List (List VecZI) := [
  [
    [],
    [],
    [],
    [],
    [],
    [(⟨-3, -1, -1⟩, ((5, -5), (-13, 2), (-2, 13))), (⟨-3, -1, 1⟩, ((-5, -5), (13, 2), (-2, -13))), (⟨-3, 1, -1⟩, ((-5, -5), (-13, -2), (2, 13))), (⟨-3, 1, 1⟩, ((5, -5), (13, -2), (2, -13))), (⟨-1, -3, -1⟩, ((-2, 13), (5, -5), (-13, 2))), (⟨-1, -3, 1⟩, ((2, 13), (-5, -5), (-13, -2))), (⟨-1, -1, -3⟩, ((-13, 2), (-2, 13), (5, -5))), (⟨-1, -1, 3⟩, ((13, 2), (2, 13), (5, 5))), (⟨-1, 1, -3⟩, ((13, 2), (-2, -13), (-5, -5))), (⟨-1, 1, 3⟩, ((-13, 2), (2, -13), (-5, 5))), (⟨-1, 3, -1⟩, ((2, 13), (5, 5), (13, 2))), (⟨-1, 3, 1⟩, ((-2, 13), (-5, 5), (13, -2))), (⟨1, -3, -1⟩, ((-2, -13), (-5, -5), (13, 2))), (⟨1, -3, 1⟩, ((2, -13), (5, -5), (13, -2))), (⟨1, -1, -3⟩, ((-13, -2), (2, 13), (-5, -5))), (⟨1, -1, 3⟩, ((13, -2), (-2, 13), (-5, 5))), (⟨1, 1, -3⟩, ((13, -2), (2, -13), (5, -5))), (⟨1, 1, 3⟩, ((-13, -2), (-2, -13), (5, 5))), (⟨1, 3, -1⟩, ((2, -13), (-5, 5), (-13, 2))), (⟨1, 3, 1⟩, ((-2, -13), (5, 5), (-13, -2))), (⟨3, -1, -1⟩, ((5, 5), (13, 2), (2, 13))), (⟨3, -1, 1⟩, ((-5, 5), (-13, 2), (2, -13))), (⟨3, 1, -1⟩, ((-5, 5), (13, -2), (-2, 13))), (⟨3, 1, 1⟩, ((5, 5), (-13, -2), (-2, -13)))],
    [(⟨-3, -1, -1⟩, ((-2, 2), (3, -3), (3, -3))), (⟨-3, -1, 1⟩, ((2, 2), (-3, -3), (3, 3))), (⟨-3, 1, -1⟩, ((2, 2), (3, 3), (-3, -3))), (⟨-3, 1, 1⟩, ((-2, 2), (-3, 3), (-3, 3))), (⟨-1, -3, -1⟩, ((3, -3), (-2, 2), (3, -3))), (⟨-1, -3, 1⟩, ((-3, -3), (2, 2), (3, 3))), (⟨-1, -1, -3⟩, ((3, -3), (3, -3), (-2, 2))), (⟨-1, -1, 3⟩, ((-3, -3), (-3, -3), (-2, -2))), (⟨-1, 1, -3⟩, ((-3, -3), (3, 3), (2, 2))), (⟨-1, 1, 3⟩, ((3, -3), (-3, 3), (2, -2))), (⟨-1, 3, -1⟩, ((-3, -3), (-2, -2), (-3, -3))), (⟨-1, 3, 1⟩, ((3, -3), (2, -2), (-3, 3))), (⟨1, -3, -1⟩, ((3, 3), (2, 2), (-3, -3))), (⟨1, -3, 1⟩, ((-3, 3), (-2, 2), (-3, 3))), (⟨1, -1, -3⟩, ((3, 3), (-3, -3), (2, 2))), (⟨1, -1, 3⟩, ((-3, 3), (3, -3), (2, -2))), (⟨1, 1, -3⟩, ((-3, 3), (-3, 3), (-2, 2))), (⟨1, 1, 3⟩, ((3, 3), (3, 3), (-2, -2))), (⟨1, 3, -1⟩, ((-3, 3), (2, -2), (3, -3))), (⟨1, 3, 1⟩, ((3, 3), (-2, -2), (3, 3))), (⟨3, -1, -1⟩, ((-2, -2), (-3, -3), (-3, -3))), (⟨3, -1, 1⟩, ((2, -2), (3, -3), (-3, 3))), (⟨3, 1, -1⟩, ((2, -2), (-3, 3), (3, -3))), (⟨3, 1, 1⟩, ((-2, -2), (3, 3), (3, 3)))],
    [],
    [],
    [],
    [],
    [],
    [(⟨-3, -1, -1⟩, ((-6, 6), (31, 13), (-13, -31))), (⟨-3, -1, 1⟩, ((6, 6), (-31, 13), (-13, 31))), (⟨-3, 1, -1⟩, ((6, 6), (31, -13), (13, -31))), (⟨-3, 1, 1⟩, ((-6, 6), (-31, -13), (13, 31))), (⟨-1, -3, -1⟩, ((-13, -31), (-6, 6), (31, 13))), (⟨-1, -3, 1⟩, ((13, -31), (6, 6), (31, -13))), (⟨-1, -1, -3⟩, ((31, 13), (-13, -31), (-6, 6))), (⟨-1, -1, 3⟩, ((-31, 13), (13, -31), (-6, -6))), (⟨-1, 1, -3⟩, ((-31, 13), (-13, 31), (6, 6))), (⟨-1, 1, 3⟩, ((31, 13), (13, 31), (6, -6))), (⟨-1, 3, -1⟩, ((13, -31), (-6, -6), (-31, 13))), (⟨-1, 3, 1⟩, ((-13, -31), (6, -6), (-31, -13))), (⟨1, -3, -1⟩, ((-13, 31), (6, 6), (-31, 13))), (⟨1, -3, 1⟩, ((13, 31), (-6, 6), (-31, -13))), (⟨1, -1, -3⟩, ((31, -13), (13, -31), (6, 6))), (⟨1, -1, 3⟩, ((-31, -13), (-13, -31), (6, -6))), (⟨1, 1, -3⟩, ((-31, -13), (13, 31), (-6, 6))), (⟨1, 1, 3⟩, ((31, -13), (-13, 31), (-6, -6))), (⟨1, 3, -1⟩, ((13, 31), (6, -6), (31, 13))), (⟨1, 3, 1⟩, ((-13, 31), (-6, -6), (31, -13))), (⟨3, -1, -1⟩, ((-6, -6), (-31, 13), (13, -31))), (⟨3, -1, 1⟩, ((6, -6), (31, 13), (13, 31))), (⟨3, 1, -1⟩, ((6, -6), (-31, -13), (-13, -31))), (⟨3, 1, 1⟩, ((-6, -6), (31, -13), (-13, 31)))],
    [(⟨-3, -1, -1⟩, ((5, -5), (-13, 2), (-2, 13))), (⟨-3, -1, 1⟩, ((-5, -5), (13, 2), (-2, -13))), (⟨-3, 1, -1⟩, ((-5, -5), (-13, -2), (2, 13))), (⟨-3, 1, 1⟩, ((5, -5), (13, -2), (2, -13))), (⟨-1, -3, -1⟩, ((-2, 13), (5, -5), (-13, 2))), (⟨-1, -3, 1⟩, ((2, 13), (-5, -5), (-13, -2))), (⟨-1, -1, -3⟩, ((-13, 2), (-2, 13), (5, -5))), (⟨-1, -1, 3⟩, ((13, 2), (2, 13), (5, 5))), (⟨-1, 1, -3⟩, ((13, 2), (-2, -13), (-5, -5))), (⟨-1, 1, 3⟩, ((-13, 2), (2, -13), (-5, 5))), (⟨-1, 3, -1⟩, ((2, 13), (5, 5), (13, 2))), (⟨-1, 3, 1⟩, ((-2, 13), (-5, 5), (13, -2))), (⟨1, -3, -1⟩, ((-2, -13), (-5, -5), (13, 2))), (⟨1, -3, 1⟩, ((2, -13), (5, -5), (13, -2))), (⟨1, -1, -3⟩, ((-13, -2), (2, 13), (-5, -5))), (⟨1, -1, 3⟩, ((13, -2), (-2, 13), (-5, 5))), (⟨1, 1, -3⟩, ((13, -2), (2, -13), (5, -5))), (⟨1, 1, 3⟩, ((-13, -2), (-2, -13), (5, 5))), (⟨1, 3, -1⟩, ((2, -13), (-5, 5), (-13, 2))), (⟨1, 3, 1⟩, ((-2, -13), (5, 5), (-13, -2))), (⟨3, -1, -1⟩, ((5, 5), (13, 2), (2, 13))), (⟨3, -1, 1⟩, ((-5, 5), (-13, 2), (2, -13))), (⟨3, 1, -1⟩, ((-5, 5), (13, -2), (-2, 13))), (⟨3, 1, 1⟩, ((5, 5), (-13, -2), (-2, -13)))]
  ],
  [
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    []
  ],
  [
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [(⟨-3, -2, 0⟩, ((0, 10), (0, -15), (-13, 0))), (⟨-3, 0, -2⟩, ((-10, 0), (0, 13), (15, 0))), (⟨-3, 0, 2⟩, ((10, 0), (0, 13), (15, 0))), (⟨-3, 2, 0⟩, ((0, -10), (0, -15), (-13, 0))), (⟨-2, -3, 0⟩, ((15, 0), (-10, 0), (0, 13))), (⟨-2, 0, -3⟩, ((0, -15), (-13, 0), (0, 10))), (⟨-2, 0, 3⟩, ((0, 15), (-13, 0), (0, 10))), (⟨-2, 3, 0⟩, ((15, 0), (10, 0), (0, -13))), (⟨0, -3, -2⟩, ((-13, 0), (0, 10), (0, -15))), (⟨0, -3, 2⟩, ((-13, 0), (0, -10), (0, -15))), (⟨0, -2, -3⟩, ((0, 13), (15, 0), (-10, 0))), (⟨0, -2, 3⟩, ((0, -13), (15, 0), (10, 0))), (⟨0, 2, -3⟩, ((0, 13), (15, 0), (10, 0))), (⟨0, 2, 3⟩, ((0, -13), (15, 0), (-10, 0))), (⟨0, 3, -2⟩, ((-13, 0), (0, 10), (0, 15))), (⟨0, 3, 2⟩, ((-13, 0), (0, -10), (0, 15))), (⟨2, -3, 0⟩, ((15, 0), (10, 0), (0, 13))), (⟨2, 0, -3⟩, ((0, -15), (-13, 0), (0, -10))), (⟨2, 0, 3⟩, ((0, 15), (-13, 0), (0, -10))), (⟨2, 3, 0⟩, ((15, 0), (-10, 0), (0, -13))), (⟨3, -2, 0⟩, ((0, 10), (0, 15), (-13, 0))), (⟨3, 0, -2⟩, ((10, 0), (0, -13), (15, 0))), (⟨3, 0, 2⟩, ((-10, 0), (0, -13), (15, 0))), (⟨3, 2, 0⟩, ((0, -10), (0, 15), (-13, 0)))],
    [(⟨-3, -2, 0⟩, ((0, 4), (0, -6), (0, 0))), (⟨-3, 0, -2⟩, ((-4, 0), (0, 0), (6, 0))), (⟨-3, 0, 2⟩, ((4, 0), (0, 0), (6, 0))), (⟨-3, 2, 0⟩, ((0, -4), (0, -6), (0, 0))), (⟨-2, -3, 0⟩, ((6, 0), (-4, 0), (0, 0))), (⟨-2, 0, -3⟩, ((0, -6), (0, 0), (0, 4))), (⟨-2, 0, 3⟩, ((0, 6), (0, 0), (0, 4))), (⟨-2, 3, 0⟩, ((6, 0), (4, 0), (0, 0))), (⟨0, -3, -2⟩, ((0, 0), (0, 4), (0, -6))), (⟨0, -3, 2⟩, ((0, 0), (0, -4), (0, -6))), (⟨0, -2, -3⟩, ((0, 0), (6, 0), (-4, 0))), (⟨0, -2, 3⟩, ((0, 0), (6, 0), (4, 0))), (⟨0, 2, -3⟩, ((0, 0), (6, 0), (4, 0))), (⟨0, 2, 3⟩, ((0, 0), (6, 0), (-4, 0))), (⟨0, 3, -2⟩, ((0, 0), (0, 4), (0, 6))), (⟨0, 3, 2⟩, ((0, 0), (0, -4), (0, 6))), (⟨2, -3, 0⟩, ((6, 0), (4, 0), (0, 0))), (⟨2, 0, -3⟩, ((0, -6), (0, 0), (0, -4))), (⟨2, 0, 3⟩, ((0, 6), (0, 0), (0, -4))), (⟨2, 3, 0⟩, ((6, 0), (-4, 0), (0, 0))), (⟨3, -2, 0⟩, ((0, 4), (0, 6), (0, 0))), (⟨3, 0, -2⟩, ((4, 0), (0, 0), (6, 0))), (⟨3, 0, 2⟩, ((-4, 0), (0, 0), (6, 0))), (⟨3, 2, 0⟩, ((0, -4), (0, 6), (0, 0)))],
    [],
    [],
    [],
    [(⟨-3, -2, 0⟩, ((0, -18), (0, 27), (39, 0))), (⟨-3, 0, -2⟩, ((18, 0), (0, -39), (-27, 0))), (⟨-3, 0, 2⟩, ((-18, 0), (0, -39), (-27, 0))), (⟨-3, 2, 0⟩, ((0, 18), (0, 27), (39, 0))), (⟨-2, -3, 0⟩, ((-27, 0), (18, 0), (0, -39))), (⟨-2, 0, -3⟩, ((0, 27), (39, 0), (0, -18))), (⟨-2, 0, 3⟩, ((0, -27), (39, 0), (0, -18))), (⟨-2, 3, 0⟩, ((-27, 0), (-18, 0), (0, 39))), (⟨0, -3, -2⟩, ((39, 0), (0, -18), (0, 27))), (⟨0, -3, 2⟩, ((39, 0), (0, 18), (0, 27))), (⟨0, -2, -3⟩, ((0, -39), (-27, 0), (18, 0))), (⟨0, -2, 3⟩, ((0, 39), (-27, 0), (-18, 0))), (⟨0, 2, -3⟩, ((0, -39), (-27, 0), (-18, 0))), (⟨0, 2, 3⟩, ((0, 39), (-27, 0), (18, 0))), (⟨0, 3, -2⟩, ((39, 0), (0, -18), (0, -27))), (⟨0, 3, 2⟩, ((39, 0), (0, 18), (0, -27))), (⟨2, -3, 0⟩, ((-27, 0), (-18, 0), (0, -39))), (⟨2, 0, -3⟩, ((0, 27), (39, 0), (0, 18))), (⟨2, 0, 3⟩, ((0, -27), (39, 0), (0, 18))), (⟨2, 3, 0⟩, ((-27, 0), (18, 0), (0, 39))), (⟨3, -2, 0⟩, ((0, -18), (0, -27), (39, 0))), (⟨3, 0, -2⟩, ((-18, 0), (0, 39), (-27, 0))), (⟨3, 0, 2⟩, ((18, 0), (0, 39), (-27, 0))), (⟨3, 2, 0⟩, ((0, 18), (0, -27), (39, 0)))],
    [(⟨-3, -2, 0⟩, ((0, 6), (0, -9), (0, 0))), (⟨-3, 0, -2⟩, ((-6, 0), (0, 0), (9, 0))), (⟨-3, 0, 2⟩, ((6, 0), (0, 0), (9, 0))), (⟨-3, 2, 0⟩, ((0, -6), (0, -9), (0, 0))), (⟨-2, -3, 0⟩, ((9, 0), (-6, 0), (0, 0))), (⟨-2, 0, -3⟩, ((0, -9), (0, 0), (0, 6))), (⟨-2, 0, 3⟩, ((0, 9), (0, 0), (0, 6))), (⟨-2, 3, 0⟩, ((9, 0), (6, 0), (0, 0))), (⟨0, -3, -2⟩, ((0, 0), (0, 6), (0, -9))), (⟨0, -3, 2⟩, ((0, 0), (0, -6), (0, -9))), (⟨0, -2, -3⟩, ((0, 0), (9, 0), (-6, 0))), (⟨0, -2, 3⟩, ((0, 0), (9, 0), (6, 0))), (⟨0, 2, -3⟩, ((0, 0), (9, 0), (6, 0))), (⟨0, 2, 3⟩, ((0, 0), (9, 0), (-6, 0))), (⟨0, 3, -2⟩, ((0, 0), (0, 6), (0, 9))), (⟨0, 3, 2⟩, ((0, 0), (0, -6), (0, 9))), (⟨2, -3, 0⟩, ((9, 0), (6, 0), (0, 0))), (⟨2, 0, -3⟩, ((0, -9), (0, 0), (0, -6))), (⟨2, 0, 3⟩, ((0, 9), (0, 0), (0, -6))), (⟨2, 3, 0⟩, ((9, 0), (-6, 0), (0, 0))), (⟨3, -2, 0⟩, ((0, 6), (0, 9), (0, 0))), (⟨3, 0, -2⟩, ((6, 0), (0, 0), (9, 0))), (⟨3, 0, 2⟩, ((-6, 0), (0, 0), (9, 0))), (⟨3, 2, 0⟩, ((0, -6), (0, 9), (0, 0)))]
  ],
  [
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [(⟨-3, -2, -1⟩, ((14, 8), (-14, -18), (-14, 12))), (⟨-3, -2, 1⟩, ((14, -8), (-14, 18), (14, 12))), (⟨-3, -1, -2⟩, ((-14, 8), (14, 12), (14, -18))), (⟨-3, -1, 2⟩, ((-14, -8), (14, -12), (-14, -18))), (⟨-3, 1, -2⟩, ((14, 8), (14, -12), (-14, -18))), (⟨-3, 1, 2⟩, ((14, -8), (14, 12), (14, -18))), (⟨-3, 2, -1⟩, ((14, -8), (14, -18), (-14, -12))), (⟨-3, 2, 1⟩, ((14, 8), (14, 18), (14, -12))), (⟨-2, -3, -1⟩, ((14, -18), (-14, 8), (14, 12))), (⟨-2, -3, 1⟩, ((-14, -18), (14, 8), (14, -12))), (⟨-2, -1, -3⟩, ((-14, -18), (-14, 12), (14, 8))), (⟨-2, -1, 3⟩, ((14, -18), (14, 12), (14, -8))), (⟨-2, 1, -3⟩, ((-14, 18), (14, 12), (14, -8))), (⟨-2, 1, 3⟩, ((14, 18), (-14, 12), (14, 8))), (⟨-2, 3, -1⟩, ((14, 18), (14, 8), (14, -12))), (⟨-2, 3, 1⟩, ((-14, 18), (-14, 8), (14, 12))), (⟨-1, -3, -2⟩, ((-14, 12), (14, 8), (-14, -18))), (⟨-1, -3, 2⟩, ((-14, -12), (14, -8), (14, -18))), (⟨-1, -2, -3⟩, ((14, 12), (14, -18), (-14, 8))), (⟨-1, -2, 3⟩, ((14, -12), (14, 18), (14, 8))), (⟨-1, 2, -3⟩, ((14, -12), (-14, -18), (-14, -8))), (⟨-1, 2, 3⟩, ((14, 12), (-14, 18), (14, -8))), (⟨-1, 3, -2⟩, ((14, 12), (14, -8), (14, -18))), (⟨-1, 3, 2⟩, ((14, -12), (14, 8), (-14, -18))), (⟨1, -3, -2⟩, ((14, 12), (14, -8), (-14, 18))), (⟨1, -3, 2⟩, ((14, -12), (14, 8), (14, 18))), (⟨1, -2, -3⟩, ((14, -12), (-14, -18), (14, 8))), (⟨1, -2, 3⟩, ((14, 12), (-14, 18), (-14, 8))), (⟨1, 2, -3⟩, ((14, 12), (14, -18), (14, -8))), (⟨1, 2, 3⟩, ((14, -12), (14, 18), (-14, -8))), (⟨1, 3, -2⟩, ((-14, 12), (14, 8), (14, 18))), (⟨1, 3, 2⟩, ((-14, -12), (14, -8), (-14, 18))), (⟨2, -3, -1⟩, ((-14, -18), (-14, -8), (14, -12))), (⟨2, -3, 1⟩, ((14, -18), (14, -8), (14, 12))), (⟨2, -1, -3⟩, ((14, -18), (-14, -12), (14, -8))), (⟨2, -1, 3⟩, ((-14, -18), (14, -12), (14, 8))), (⟨2, 1, -3⟩, ((14, 18), (14, -12), (14, 8))), (⟨2, 1, 3⟩, ((-14, 18), (-14, -12), (14, -8))), (⟨2, 3, -1⟩, ((-14, 18), (14, -8), (14, 12))), (⟨2, 3, 1⟩, ((14, 18), (-14, -8), (14, -12))), (⟨3, -2, -1⟩, ((14, -8), (14, -18), (14, 12))), (⟨3, -2, 1⟩, ((14, 8), (14, 18), (-14, 12))), (⟨3, -1, -2⟩, ((14, 8), (14, -12), (14, 18))), (⟨3, -1, 2⟩, ((14, -8), (14, 12), (-14, 18))), (⟨3, 1, -2⟩, ((-14, 8), (14, 12), (-14, 18))), (⟨3, 1, 2⟩, ((-14, -8), (14, -12), (14, 18))), (⟨3, 2, -1⟩, ((14, 8), (-14, -18), (14, -12))), (⟨3, 2, 1⟩, ((14, -8), (-14, 18), (-14, -12)))],
    [(⟨-3, -2, -1⟩, ((22, 24), (-18, -26), (-30, -20))), (⟨-3, -2, 1⟩, ((22, -24), (-18, 26), (30, -20))), (⟨-3, -1, -2⟩, ((-22, 24), (30, -20), (18, -26))), (⟨-3, -1, 2⟩, ((-22, -24), (30, 20), (-18, -26))), (⟨-3, 1, -2⟩, ((22, 24), (30, 20), (-18, -26))), (⟨-3, 1, 2⟩, ((22, -24), (30, -20), (18, -26))), (⟨-3, 2, -1⟩, ((22, -24), (18, -26), (-30, 20))), (⟨-3, 2, 1⟩, ((22, 24), (18, 26), (30, 20))), (⟨-2, -3, -1⟩, ((18, -26), (-22, 24), (30, -20))), (⟨-2, -3, 1⟩, ((-18, -26), (22, 24), (30, 20))), (⟨-2, -1, -3⟩, ((-18, -26), (-30, -20), (22, 24))), (⟨-2, -1, 3⟩, ((18, -26), (30, -20), (22, -24))), (⟨-2, 1, -3⟩, ((-18, 26), (30, -20), (22, -24))), (⟨-2, 1, 3⟩, ((18, 26), (-30, -20), (22, 24))), (⟨-2, 3, -1⟩, ((18, 26), (22, 24), (30, 20))), (⟨-2, 3, 1⟩, ((-18, 26), (-22, 24), (30, -20))), (⟨-1, -3, -2⟩, ((-30, -20), (22, 24), (-18, -26))), (⟨-1, -3, 2⟩, ((-30, 20), (22, -24), (18, -26))), (⟨-1, -2, -3⟩, ((30, -20), (18, -26), (-22, 24))), (⟨-1, -2, 3⟩, ((30, 20), (18, 26), (22, 24))), (⟨-1, 2, -3⟩, ((30, 20), (-18, -26), (-22, -24))), (⟨-1, 2, 3⟩, ((30, -20), (-18, 26), (22, -24))), (⟨-1, 3, -2⟩, ((30, -20), (22, -24), (18, -26))), (⟨-1, 3, 2⟩, ((30, 20), (22, 24), (-18, -26))), (⟨1, -3, -2⟩, ((30, -20), (22, -24), (-18, 26))), (⟨1, -3, 2⟩, ((30, 20), (22, 24), (18, 26))), (⟨1, -2, -3⟩, ((30, 20), (-18, -26), (22, 24))), (⟨1, -2, 3⟩, ((30, -20), (-18, 26), (-22, 24))), (⟨1, 2, -3⟩, ((30, -20), (18, -26), (22, -24))), (⟨1, 2, 3⟩, ((30, 20), (18, 26), (-22, -24))), (⟨1, 3, -2⟩, ((-30, -20), (22, 24), (18, 26))), (⟨1, 3, 2⟩, ((-30, 20), (22, -24), (-18, 26))), (⟨2, -3, -1⟩, ((-18, -26), (-22, -24), (30, 20))), (⟨2, -3, 1⟩, ((18, -26), (22, -24), (30, -20))), (⟨2, -1, -3⟩, ((18, -26), (-30, 20), (22, -24))), (⟨2, -1, 3⟩, ((-18, -26), (30, 20), (22, 24))), (⟨2, 1, -3⟩, ((18, 26), (30, 20), (22, 24))), (⟨2, 1, 3⟩, ((-18, 26), (-30, 20), (22, -24))), (⟨2, 3, -1⟩, ((-18, 26), (22, -24), (30, -20))), (⟨2, 3, 1⟩, ((18, 26), (-22, -24), (30, 20))), (⟨3, -2, -1⟩, ((22, -24), (18, -26), (30, -20))), (⟨3, -2, 1⟩, ((22, 24), (18, 26), (-30, -20))), (⟨3, -1, -2⟩, ((22, 24), (30, 20), (18, 26))), (⟨3, -1, 2⟩, ((22, -24), (30, -20), (-18, 26))), (⟨3, 1, -2⟩, ((-22, 24), (30, -20), (-18, 26))), (⟨3, 1, 2⟩, ((-22, -24), (30, 20), (18, 26))), (⟨3, 2, -1⟩, ((22, 24), (-18, -26), (30, 20))), (⟨3, 2, 1⟩, ((22, -24), (-18, 26), (-30, 20)))],
    [],
    []
  ],
  [
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    []
  ],
  [
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [(⟨-4, -1, 0⟩, ((7, 0), (-28, 0), (0, 17))), (⟨-4, 0, -1⟩, ((0, -7), (-17, 0), (0, 28))), (⟨-4, 0, 1⟩, ((0, 7), (-17, 0), (0, 28))), (⟨-4, 1, 0⟩, ((7, 0), (28, 0), (0, -17))), (⟨-1, -4, 0⟩, ((0, 28), (0, -7), (-17, 0))), (⟨-1, 0, -4⟩, ((-28, 0), (0, 17), (7, 0))), (⟨-1, 0, 4⟩, ((28, 0), (0, 17), (7, 0))), (⟨-1, 4, 0⟩, ((0, -28), (0, -7), (-17, 0))), (⟨0, -4, -1⟩, ((0, 17), (7, 0), (-28, 0))), (⟨0, -4, 1⟩, ((0, -17), (7, 0), (28, 0))), (⟨0, -1, -4⟩, ((-17, 0), (0, 28), (0, -7))), (⟨0, -1, 4⟩, ((-17, 0), (0, -28), (0, -7))), (⟨0, 1, -4⟩, ((-17, 0), (0, 28), (0, 7))), (⟨0, 1, 4⟩, ((-17, 0), (0, -28), (0, 7))), (⟨0, 4, -1⟩, ((0, 17), (7, 0), (28, 0))), (⟨0, 4, 1⟩, ((0, -17), (7, 0), (-28, 0))), (⟨1, -4, 0⟩, ((0, 28), (0, 7), (-17, 0))), (⟨1, 0, -4⟩, ((28, 0), (0, -17), (7, 0))), (⟨1, 0, 4⟩, ((-28, 0), (0, -17), (7, 0))), (⟨1, 4, 0⟩, ((0, -28), (0, 7), (-17, 0))), (⟨4, -1, 0⟩, ((7, 0), (28, 0), (0, 17))), (⟨4, 0, -1⟩, ((0, -7), (-17, 0), (0, -28))), (⟨4, 0, 1⟩, ((0, 7), (-17, 0), (0, -28))), (⟨4, 1, 0⟩, ((7, 0), (-28, 0), (0, -17)))],
    [(⟨-4, -1, 0⟩, ((-1, 0), (4, 0), (0, 0))), (⟨-4, 0, -1⟩, ((0, 1), (0, 0), (0, -4))), (⟨-4, 0, 1⟩, ((0, -1), (0, 0), (0, -4))), (⟨-4, 1, 0⟩, ((-1, 0), (-4, 0), (0, 0))), (⟨-1, -4, 0⟩, ((0, -4), (0, 1), (0, 0))), (⟨-1, 0, -4⟩, ((4, 0), (0, 0), (-1, 0))), (⟨-1, 0, 4⟩, ((-4, 0), (0, 0), (-1, 0))), (⟨-1, 4, 0⟩, ((0, 4), (0, 1), (0, 0))), (⟨0, -4, -1⟩, ((0, 0), (-1, 0), (4, 0))), (⟨0, -4, 1⟩, ((0, 0), (-1, 0), (-4, 0))), (⟨0, -1, -4⟩, ((0, 0), (0, -4), (0, 1))), (⟨0, -1, 4⟩, ((0, 0), (0, 4), (0, 1))), (⟨0, 1, -4⟩, ((0, 0), (0, -4), (0, -1))), (⟨0, 1, 4⟩, ((0, 0), (0, 4), (0, -1))), (⟨0, 4, -1⟩, ((0, 0), (-1, 0), (-4, 0))), (⟨0, 4, 1⟩, ((0, 0), (-1, 0), (4, 0))), (⟨1, -4, 0⟩, ((0, -4), (0, -1), (0, 0))), (⟨1, 0, -4⟩, ((-4, 0), (0, 0), (-1, 0))), (⟨1, 0, 4⟩, ((4, 0), (0, 0), (-1, 0))), (⟨1, 4, 0⟩, ((0, 4), (0, -1), (0, 0))), (⟨4, -1, 0⟩, ((-1, 0), (-4, 0), (0, 0))), (⟨4, 0, -1⟩, ((0, 1), (0, 0), (0, 4))), (⟨4, 0, 1⟩, ((0, -1), (0, 0), (0, 4))), (⟨4, 1, 0⟩, ((-1, 0), (4, 0), (0, 0)))]
  ]
]
def a2_10_D : List Int := [12, 48, 24, 600, 120, 432, 288, 192, 96, 108, 864, 7776, 2400, 240]
def a2_10_S : List (List Int) := [
  [0, 48, 24, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [48, 0, 0, 72, 24, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [24, 0, 0, -24, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 72, -24, 0, 0, 48, -96, -72, 48, 0, 0, 0, 120, 24],
  [0, 24, 0, 0, 0, 48, 0, 24, 0, 0, 0, 0, -24, 0],
  [0, 0, 0, 48, 48, 0, 0, 0, 0, 0, -144, 144, 0, 0],
  [0, 0, 0, -96, 0, 0, 0, 0, 0, 0, 96, -288, 0, 0],
  [0, 0, 0, -72, 24, 0, 0, 0, 0, 0, 0, 192, 0, 0],
  [0, 0, 0, 48, 0, 0, 0, 0, 0, 0, -48, 48, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -48, 24],
  [0, 0, 0, 0, 0, -144, 96, 0, -48, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 144, -288, 192, 48, 0, 0, 0, 0, 0],
  [0, 0, 0, 120, -24, 0, 0, 0, 0, -48, 0, 0, 0, 0],
  [0, 0, 0, 24, 0, 0, 0, 0, 0, 24, 0, 0, 0, 0]
]
def a2_10_ts : List Int := [11, 12, 13, 14, 16, 17]
def a2_10_cs : List Int := [263609883822791132, 349717547689933248, 452682399719435548, 574004439911298032, 877720084782103552, 1063113689461046588]
def a2_10_aq : List Int := [76032470633015776941694047312944999543650424952684594817653270454860343194265344, 57311710215066254884072012406955868061115493581087620248467132126875705045181296, 44275878105160052511524419378497841552847523653215980228535433890544979446781696, 34917692890017254143563787266468010884176034104211663272784232799663783298500544, 22835196662162260670742752705132391082980692790760791746688094653117584087914479, 18853026679103314465717804602333177292630937153674927439430358243702773448118016]
def a2_10_G : List (List (List Int)) := [
  [
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 9504, -2640, 0, 0, 0, 0, 0, -19536, 9504],
    [0, 0, 0, 0, 0, -2640, 1056, 0, 0, 0, 0, 0, 3168, -2640],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, -19536, 3168, 0, 0, 0, 0, 0, 55968, -19536],
    [0, 0, 0, 0, 0, 9504, -2640, 0, 0, 0, 0, 0, -19536, 9504]
  ],
  [
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  ],
  [
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 11856, 3120, 0, 0, 0, -26208, 4680],
    [0, 0, 0, 0, 0, 0, 0, 3120, 1248, 0, 0, 0, -5616, 1872],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, -26208, -5616, 0, 0, 0, 61776, -8424],
    [0, 0, 0, 0, 0, 0, 0, 4680, 1872, 0, 0, 0, -8424, 2808]
  ],
  [
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 53760, 67200, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 67200, 161280, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  ],
  [
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  ],
  [
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 26928, -2856],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2856, 408]
  ]
]
def a2_10_q : List Int := [32, 16, 16, 4, 8, 4, 4, 8, 8, 8, 2, 1, 2, 4]
def a2_10_M : List (List Int) := [
  [726116417935445541959645578910332694889162510178538349510441868800000, -586767416169454188002169995861650747412983332850175054855892969758592, -293383708084727094001084997930825373706491666425087527427946484879296, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-586767416169454188002169995861650747412983332850175054855892969758592, 726116417935445541959645578910332694889162510178538349510441868800000, 0, -110018890531772660250406874224059515139934374909407822785479931829736, -73345927021181773500271249482706343426622916606271881856986621219824, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-293383708084727094001084997930825373706491666425087527427946484879296, 0, 363058208967722770979822789455166347444581255089269174755220934400000, 36672963510590886750135624741353171713311458303135940928493310609912, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, -110018890531772660250406874224059515139934374909407822785479931829736, 36672963510590886750135624741353171713311458303135940928493310609912, 567278451512066829655973108523697417882158211076983085555032710000000, 0, -18336481755295443375067812370676585856655729151567970464246655304956, 36672963510590886750135624741353171713311458303135940928493310609912, 55009445265886330125203437112029757569967187454703911392739965914868, -36672963510590886750135624741353171713311458303135940928493310609912, 0, 0, 0, -22920602194119304218834765463345732320819661439459963080308319131195, -9168240877647721687533906185338292928327864575783985232123327652478],
  [0, -73345927021181773500271249482706343426622916606271881856986621219824, 0, 0, 453822761209653463724778486818957934305726568861586468444026168000000, -36672963510590886750135624741353171713311458303135940928493310609912, 0, -36672963510590886750135624741353171713311458303135940928493310609912, 0, 0, 0, 0, 9168240877647721687533906185338292928327864575783985232123327652478, 0],
  [0, 0, 0, -18336481755295443375067812370676585856655729151567970464246655304956, -36672963510590886750135624741353171713311458303135940928493310609912, 407049286089101132984543524588600582290625522628351216607616051200000, 386444166551940102154753763461544051257885929743501386668750000000, 0, 0, 0, 27504722632943165062601718556014878784983593727351955696369982957434, -13752361316471582531300859278007439392491796863675977848184991478717, 1429843416242178377972588924807712989654177940050955130674375000000, -1391198999586984367757113548461558584528389347076604992007500000000],
  [0, 0, 0, 36672963510590886750135624741353171713311458303135940928493310609912, 0, 386444166551940102154753763461544051257885929743501386668750000000, 272139079059171302194005190585990142962932786945054480511748200800000, 0, 0, 0, -18336481755295443375067812370676585856655729151567970464246655304956, 27504722632943165062601718556014878784983593727351955696369982957434, -231866499931164061292852258076926430754731557846100832001250000000, 386444166551940102154753763461544051257885929743501386668750000000],
  [0, 0, 0, 55009445265886330125203437112029757569967187454703911392739965914868, -36672963510590886750135624741353171713311458303135940928493310609912, 0, 0, 722073926660047357356574521841325718113961116768683470137286868800000, -1063813493525838053439751860264993888210893002593389308725000000000, 0, 0, -36672963510590886750135624741353171713311458303135940928493310609912, 2234008336404259912223478906556487165242875305446117548322500000000, -797860120144378540079813895198745416158169751945041981543750000000],
  [0, 0, 0, -36672963510590886750135624741353171713311458303135940928493310609912, 0, 0, 0, -1063813493525838053439751860264993888210893002593389308725000000000, 362632683570312435758446888711060349889296897888231819031730934400000, 0, 18336481755295443375067812370676585856655729151567970464246655304956, -9168240877647721687533906185338292928327864575783985232123327652478, 478716072086627124047888337119247249694901851167025188926250000000, -319144048057751416031925558079498166463267900778016792617500000000],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 408440485088688117352300638137062140875153911975427821599623551200000, 0, 0, 18336481755295443375067812370676585856655729151567970464246655304956, -18336481755295443375067812370676585856655729151567970464246655304956],
  [0, 0, 0, 0, 0, 27504722632943165062601718556014878784983593727351955696369982957434, -18336481755295443375067812370676585856655729151567970464246655304956, 0, 18336481755295443375067812370676585856655729151567970464246655304956, 0, 203316741756027113571497794715265882548831318623698620727424275600000, -564687992698090690407827720790742430466023352509556295242187500000, 0, 0],
  [0, 0, 0, 0, 0, -13752361316471582531300859278007439392491796863675977848184991478717, 27504722632943165062601718556014878784983593727351955696369982957434, -36672963510590886750135624741353171713311458303135940928493310609912, -9168240877647721687533906185338292928327864575783985232123327652478, 0, -564687992698090690407827720790742430466023352509556295242187500000, 458817920133536423192848824639246017567988922949344831745285870100000, 0, 0],
  [0, 0, 0, -22920602194119304218834765463345732320819661439459963080308319131195, 9168240877647721687533906185338292928327864575783985232123327652478, 1429843416242178377972588924807712989654177940050955130674375000000, -231866499931164061292852258076926430754731557846100832001250000000, 2234008336404259912223478906556487165242875305446117548322500000000, 478716072086627124047888337119247249694901851167025188926250000000, 18336481755295443375067812370676585856655729151567970464246655304956, 0, 0, 563669480159688673979891530939775277297893289562778382455668335000000, 1840711879395104472666318146540669343033233782092399336408750000000],
  [0, 0, 0, -9168240877647721687533906185338292928327864575783985232123327652478, 0, -1391198999586984367757113548461558584528389347076604992007500000000, 386444166551940102154753763461544051257885929743501386668750000000, -797860120144378540079813895198745416158169751945041981543750000000, -319144048057751416031925558079498166463267900778016792617500000000, -18336481755295443375067812370676585856655729151567970464246655304956, 0, 0, 1840711879395104472666318146540669343033233782092399336408750000000, 225266014595171303717848810558488207538885192885657066545816834000000]
]
def a2_10_L : List (List Int) := [
  [100000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-80809070, 100000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-40404535, -94096610, 100000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, -43666174, -311915866, 100000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, -29110783, -322017147, -79589721, 100000000, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, -5901333, -382524039, 100000000, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 11802665, 217783269, 54418348, 100000000, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 17703998, 53042498, 14504810, -27121776, 100000000, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, -11802665, -217783269, -54234203, 91367760, 10470276, 100000000, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 100000000, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 13106332, -23437553, -1877216, 60914742, 0, 100000000, 0, 0, 0],
  [0, 0, 0, 0, 0, -6553166, 24622962, -3631086, -43038658, 0, 24309853, 100000000, 0, 0],
  [0, 0, 0, -7376666, -67706442, -16503416, 28911628, 3931254, -76008511, 4489396, 42173863, -14754824, 100000000, 0],
  [0, 0, 0, -2950666, -54445817, -14221474, 23646679, 2614689, -61881855, -4489396, 34451231, -12092686, -22374960, 100000000]
]
def a2_10_d : List Int := [185622728, 64409124, 5478936, 79431213, 3426129, 53647733, 36325423, 177334989, 27297584, 104412715, 38866796, 107271215, 112091317, 30807023]
private theorem a2_10_wm_0 : checkFourNegSMatch (a2_10_bs.getD 0 []) (a2_10_ws.getD 0 []) = true := by decide +kernel
private theorem a2_10_wm_1 : checkFourNegSMatch (a2_10_bs.getD 1 []) (a2_10_ws.getD 1 []) = true := by decide +kernel
private theorem a2_10_wm_2 : checkFourNegSMatch (a2_10_bs.getD 2 []) (a2_10_ws.getD 2 []) = true := by decide +kernel
private theorem a2_10_wm_3 : checkFourNegSMatch (a2_10_bs.getD 3 []) (a2_10_ws.getD 3 []) = true := by decide +kernel
private theorem a2_10_wm_4 : checkFourNegSMatch (a2_10_bs.getD 4 []) (a2_10_ws.getD 4 []) = true := by decide +kernel
private theorem a2_10_wm_5 : checkFourNegSMatch (a2_10_bs.getD 5 []) (a2_10_ws.getD 5 []) = true := by decide +kernel
private theorem a2_10_wm_6 : checkFourNegSMatch (a2_10_bs.getD 6 []) (a2_10_ws.getD 6 []) = true := by decide +kernel
private theorem a2_10_wm_7 : checkFourNegSMatch (a2_10_bs.getD 7 []) (a2_10_ws.getD 7 []) = true := by decide +kernel
private theorem a2_10_wm_8 : checkFourNegSMatch (a2_10_bs.getD 8 []) (a2_10_ws.getD 8 []) = true := by decide +kernel
private theorem a2_10_wm_9 : checkFourNegSMatch (a2_10_bs.getD 9 []) (a2_10_ws.getD 9 []) = true := by decide +kernel
private theorem a2_10_wm_10 : checkFourNegSMatch (a2_10_bs.getD 10 []) (a2_10_ws.getD 10 []) = true := by decide +kernel
private theorem a2_10_wm_11 : checkFourNegSMatch (a2_10_bs.getD 11 []) (a2_10_ws.getD 11 []) = true := by decide +kernel
private theorem a2_10_wm_12 : checkFourNegSMatch (a2_10_bs.getD 12 []) (a2_10_ws.getD 12 []) = true := by decide +kernel
private theorem a2_10_wm_13 : checkFourNegSMatch (a2_10_bs.getD 13 []) (a2_10_ws.getD 13 []) = true := by decide +kernel
theorem e2e_a2_10 :
    (∀ i, i < 14 → checkFourNegSMatch (a2_10_bs.getD i []) (a2_10_ws.getD i []) = true) ∧
    checkSchurFromWs 10 a2_10_ts a2_10_bs a2_10_ws a2_10_pws a2_10_D a2_10_S a2_10_G
      67836859549411659132109363398717014016 1 a2_10_q 20042910750329067477649873317677838901416316342937083134884389168151359831836830281512830298129408 50000 80809 101011250000000 a2_10_cs a2_10_aq a2_10_M = true ∧
    checkIntSOS 14 1528040146274620281255651030889715488054644095963997538687221275413 3906250000000000000000 a2_10_M a2_10_L a2_10_d = true := by
  have hwm : ∀ i, i < 14 → checkFourNegSMatch (a2_10_bs.getD i []) (a2_10_ws.getD i []) = true := by
    intro i hi
    match i with
    | 0 => exact a2_10_wm_0
    | 1 => exact a2_10_wm_1
    | 2 => exact a2_10_wm_2
    | 3 => exact a2_10_wm_3
    | 4 => exact a2_10_wm_4
    | 5 => exact a2_10_wm_5
    | 6 => exact a2_10_wm_6
    | 7 => exact a2_10_wm_7
    | 8 => exact a2_10_wm_8
    | 9 => exact a2_10_wm_9
    | 10 => exact a2_10_wm_10
    | 11 => exact a2_10_wm_11
    | 12 => exact a2_10_wm_12
    | 13 => exact a2_10_wm_13
    | _ + 14 => omega
  exact ⟨hwm, by decide +kernel, by decide +kernel⟩

theorem abc_e2e_quad_nn_a2_10 (x : Nat → Int) : 0 ≤ quadFormZ 14 (matGetZ a2_10_M) x :=
  checkIntSOS_sound _ _ _ _ _ _ x e2e_a2_10.2.2

def a2_10_c : List Int := [-100000, -41959, -39829, -1424, -3422, -222, 198, 41, -295, -2, 30, -5, -15, -58]
def listDotZ (u v : List Int) : Int := (List.zipWith (· * ·) u v).foldl (· + ·) 0
def primDenZ : Int := listDotZ (a2_10_c.map (fun z => z * z)) a2_10_D
def primNumZ4 : Int := listDotZ a2_10_c (a2_10_S.map (fun row => listDotZ row a2_10_c))
theorem abc_primal_hi : 0 < primNumZ4 ∧ primDenZ * 4 * 100000 < primNumZ4 * 161619 := by
  exact ⟨by decide, by decide⟩

#print axioms e2e_a2_10
#print axioms abc_e2e_quad_nn_a2_10
#print axioms abc_primal_hi

end NS.HeliumABC.E2E
