"""
Relay-ladder laboratory for the Navier–Stokes blow-up heuristic.

Part A  -- Idealised relay ("سُلّم الدوامات").
    Shell n has length L_n = L_0 / lam**n and energy E_n.
    Velocity  u_n = sqrt(E_n / L_n**3)            (3-D, constants dropped)
    Turnover  tau_n = L_n / u_n                    (time to hand over the baton)
    Viscous loss during the hand-over: factor exp(-nu*tau_n/L_n**2) = exp(-1/Re_n)
    Leakage: only a fraction r of the energy lands in the next ring.
        E_{n+1} = r * E_n * exp(-1/Re_n)
    Everything collapses EXACTLY to a 1-D map for the shell Reynolds number
        Re_{n+1} = Re_n * sqrt(lam * r) * exp(-1/(2 Re_n)).
    => blow-up  iff  r > 1/lam  and  Re_0 >= Re* = 1/ln(lam*r).
       Re_0 == Re* is an exactly self-similar (critical, unstable) blow-up.

Part B  -- Katz–Pavlović dyadic model (a standard caricature of 3-D Euler/NS):
        a_j' = lam^j a_{j-1}^2 - lam^{j+1} a_j a_{j+1} - nu lam^{2 g j} a_j,
        lam = 2^{5/2}  (3-D scaling),  g = 2/5 corresponds to the true Laplacian.
    We measure the per-shell energy ratio that a *natural* cascade achieves
    and compare it with the critical ratio 1/2 from Part A.
"""
import json
import math
import os

import numpy as np
from scipy.integrate import solve_ivp
import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt

OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "out")
os.makedirs(OUT, exist_ok=True)
results = {}


# ----------------------------------------------------------------------------
# Part A: relay map
# ----------------------------------------------------------------------------
def relay(r, Re0, lam=2.0, nmax=200, L0=1.0, nu=1.0, Re_cap=1e12):
    """Iterate the relay. Returns arrays (Re_n, tau_n) and a verdict."""
    Re, taus, Res = Re0, [], []
    L = L0
    for n in range(nmax):
        Res.append(Re)
        taus.append(L * L / (nu * Re))           # tau_n = L_n^2 / (nu Re_n)
        if Re > Re_cap:
            return np.array(Res), np.array(taus), "blowup"
        if Re < 1e-3:
            return np.array(Res), np.array(taus), "fizzle"
        Re = Re * math.sqrt(lam * r) * math.exp(-1.0 / (2.0 * Re))
        L /= lam
    return np.array(Res), np.array(taus), "undecided"


def re_star(r, lam=2.0):
    return 1.0 / math.log(lam * r) if lam * r > 1 else math.inf


# A1: the user's own numbers, checked
#   "half the size, double the speed"  -> E ratio = 4/8 = 1/2  (critical!)
#   "half the time per step"           -> actually tau ratio = (1/2)/2 = 1/4
#   energy-conserving relay            -> u ratio 2^{3/2}, tau ratio 2^{-5/2}
results["A1_user_numbers"] = {
    "energy_ratio_if_half_size_double_speed": (2**2) / (2**3),
    "time_ratio_if_half_size_double_speed": 0.5 / 2,
    "total_time_user_claim_s": 2.0,
    "total_time_actual_if_double_speed_s": 1 / (1 - 0.25),
    "energy_conserving_speed_ratio": 2**1.5,
    "energy_conserving_time_ratio": 2**-2.5,
    "energy_conserving_total_time_s": 1 / (1 - 2**-2.5),
}

# A2: trajectories around the unstable fixed point
r = 0.6
rs = re_star(r)
fig, ax = plt.subplots(1, 2, figsize=(11, 4.2))
labels = {0: "slightly above Re* -> blow-up (Re -> inf)",
          1: "exactly Re* -> self-similar blow-up (unstable)",
          2: "slightly below Re* -> viscosity wins",
          3: "real water Re0=1e6 -> blow-up"}
for k, (Re0, c) in enumerate([(rs * 1.02, "C3"), (rs, "k"), (rs * 0.98, "C0"), (1e6, "C2")]):
    R, T, v = relay(r, Re0, nmax=120)
    ax[0].semilogy(R, color=c, label=labels[k])
R, T, v = relay(0.5, 50.0, nmax=400)
ax[0].semilogy(R, "C1--", label=f"r=1/2 (user's 'double speed'), Re0=50 -> {v}")
ax[0].axhline(rs, color="gray", lw=0.6)
ax[0].set_xlabel("step n (ring size 2^-n m)")
ax[0].set_ylabel("ring Reynolds number Re_n")
ax[0].set_title(f"Relay map, r={r}, Re*={rs:.3f}")
ax[0].legend(fontsize=7)
ax[0].set_ylim(1e-3, 1e13)

# A3: phase diagram r vs Re0
r_grid = np.linspace(0.30, 1.0, 141)
Re_grid = np.logspace(-1, 3, 161)
Z = np.zeros((len(Re_grid), len(r_grid)))
for i, Re0 in enumerate(Re_grid):
    for j, rr in enumerate(r_grid):
        Rn, _, v = relay(rr, Re0, nmax=6000)
        if v == "undecided":             # extremely slow drift near r = 1/2
            v = "blowup" if Rn[-1] > Rn[0] else "fizzle"
        Z[i, j] = 1 if v == "blowup" else 0
ax[1].pcolormesh(r_grid, Re_grid, Z, cmap="RdYlBu_r", shading="auto", alpha=0.7)
rr = r_grid[r_grid > 0.5 + 1e-9]
ax[1].plot(rr, [re_star(x) for x in rr], "k-", lw=2, label="theory  Re* = 1/ln(2r)")
ax[1].axvline(0.5, color="k", ls="--", lw=1, label="r = 1/2 (critical leakage)")
ax[1].set_yscale("log")
ax[1].set_xlabel("fraction of energy kept per hand-over, r")
ax[1].set_ylabel("initial Reynolds number Re_0")
ax[1].set_title("red = blow-up, blue = viscosity wins")
ax[1].legend(fontsize=8, loc="upper right")
fig.tight_layout()
fig.savefig(os.path.join(OUT, "A_relay_map.png"), dpi=140)
plt.close(fig)

# verify the numerical boundary matches theory
mism = 0
for j, rr in enumerate(r_grid):
    for i, Re0 in enumerate(Re_grid):
        pred = 1 if (rr > 0.5 and Re0 > re_star(rr) * 1.0001) else 0
        if rr > 0.5 and abs(Re0 / re_star(rr) - 1) < 0.03:
            continue  # skip cells straddling the boundary
        mism += int(pred != Z[i, j])
results["A3_phase_diagram_mismatches_vs_theory"] = mism

# A4: blow-up time at the exact self-similar fixed point vs geometric formula
R, T, v = relay(r, rs, nmax=60)
results["A4_selfsimilar"] = {
    "r": r, "Re_star": rs,
    "numerical_time_sum_60_steps": float(T.sum()),
    "geometric_formula": 1.0 / (rs * (1 - 0.25)),
}
# real water: L0 = 1 m, u0 = 1 m/s, nu = 1e-6 m^2/s
results["A5_real_water_Re0"] = 1.0 * 1.0 / 1e-6


# ----------------------------------------------------------------------------
# Part B: Katz–Pavlović dyadic model
# ----------------------------------------------------------------------------
LAM = 2 ** 2.5


def kp_rhs(nu, g, N, sink_from=None, sink=0.0):
    lj = LAM ** np.arange(N)
    diss = nu * LAM ** (2 * g * np.arange(N))
    if sink_from is not None:
        diss = diss.copy()
        diss[sink_from:] += sink * lj[sink_from:]

    def f(t, a):
        am1 = np.concatenate(([0.0], a[:-1]))
        ap1 = np.concatenate((a[1:], [0.0]))
        return lj * am1 ** 2 - LAM * lj * a * ap1 - diss * a
    return f


def run_kp(nu, g, N, T, sink_from=None, sink=0.0, npts=4000):
    a0 = np.zeros(N); a0[0] = 1.0
    sol = solve_ivp(kp_rhs(nu, g, N, sink_from, sink), (0, T), a0,
                    method="LSODA", rtol=1e-9, atol=1e-14,
                    t_eval=np.linspace(0, T, npts))
    return sol


# B1: inviscid core with an absorbing layer at the top shells -> measure the
#     self-similar cascade profile and the per-shell energy ratio
N = 18
sol = run_kp(0.0, 0.4, N, T=4.0, sink_from=N - 3, sink=5.0)
a = sol.y
E = (a ** 2).sum(0)
# time-averaged energy spectrum during the developed cascade (late times)
late = sol.t > 2.0
spec = (a[:, late] ** 2).mean(1)
js = np.arange(3, N - 4)
slope = np.polyfit(js, np.log2(spec[js]), 1)[0]
ratio = 2 ** slope
pr = (E ** 2) / (a ** 4).sum(0)   # participation ratio: how many shells hold energy
results["B1_inviscid_cascade"] = {
    "energy_left_at_T": float(E[-1]),
    "fitted_log2_slope_per_shell": float(slope),
    "per_shell_energy_ratio": float(ratio),
    "theory_self_similar_ratio_lambda^-2/3": LAM ** (-2 / 3),
    "critical_ratio_from_PartA": 0.5,
    "max_participation_ratio": float(pr.max()),
}

fig, ax = plt.subplots(1, 3, figsize=(15, 4.2))
for j in range(0, N - 3, 2):
    ax[0].plot(sol.t, a[j] ** 2, lw=1, label=f"shell {j}")
ax[0].set_yscale("log"); ax[0].set_ylim(1e-12, 1.2)
ax[0].set_xlabel("t"); ax[0].set_ylabel("shell energy a_j^2")
ax[0].set_title("Inviscid dyadic cascade: energy smears over many shells")
ax[0].legend(fontsize=6, ncol=2)
ax[1].semilogy(np.arange(N - 3), spec[:N - 3], "o-", label="cascade spectrum (shells 0..14)")
ax[1].semilogy(js, spec[js[0]] * (0.5 ** (js - js[0])), "k--",
               label="critical decay r = 1/2 (Part A threshold)")
ax[1].semilogy(js, spec[js[0]] * (LAM ** (-2 / 3)) ** (js - js[0]), "r:",
               label=f"Kolmogorov r = lam^(-2/3) = {LAM**(-2/3):.3f}")
ax[1].set_ylim(1e-10, 2.0)
ax[1].set_xlabel("shell j")
ax[1].set_title(f"Measured energy ratio r = {ratio:.3f} < 1/2")
ax[1].legend(fontsize=7)

# B2: viscous runs: does the peak "enstrophy" converge as N grows?
def peak_enstrophy(nu, g, N, T):
    s = run_kp(nu, g, N, T, npts=3000)
    k2 = (2.0 ** np.arange(N)) ** 2
    ens = (k2[:, None] * s.y ** 2).sum(0)
    return float(ens.max()), float((s.y[:, -1] ** 2).sum())

B2 = {}
for g, lab in [(0.4, "g=2/5 (true 3D NS viscosity)"), (0.2, "g=1/5 (weak viscosity -> blow-up)")]:
    vals = []
    for NN in (10, 12, 14, 16):
        pe, Ef = peak_enstrophy(1e-2, g, NN, T=4.0)
        vals.append(pe)
        B2[f"{lab} N={NN}"] = {"peak_enstrophy": pe, "final_energy": Ef}
    ax[2].semilogy((10, 12, 14, 16), vals, "o-", label=lab)
ax[2].set_xlabel("number of resolved shells N")
ax[2].set_ylabel("max_t sum 4^j a_j^2")
ax[2].set_title("Viscous peak enstrophy (nu=0.01)")
ax[2].legend(fontsize=8)
fig.tight_layout()
fig.savefig(os.path.join(OUT, "B_dyadic_model.png"), dpi=140)
plt.close(fig)
results["B2_viscous"] = B2

with open(os.path.join(OUT, "results.json"), "w") as fh:
    json.dump(results, fh, indent=2)
print(json.dumps(results, indent=2))
