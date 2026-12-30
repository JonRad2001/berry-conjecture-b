# Glatte Korrekturen beliebiger fester Ordnung

Für Jonathan Radeck durch OpenAI Codex am 30.12.2026. **Konstruktion der Koeffizienten.** Die Konvergenz der Reihe und die exakten Gleichungen folgen in [Konvergenz.md](Konvergenz.md).

Wir verwenden Berrys Austauschgleichung aus [FesterHorizont §2](FesterHorizont.md), das homogene Vergleichsproblem aus [Popawalas Schritt 25](https://github.com/Rishi0507/berry-bandit-conjecture-1972/blob/aa2359eb77098d6e927df427e6f201503f664d49/PROOF.md) und die stationäre Lösung in [Leiter.md](Leiter.md).

## 1. Aufgabe

Wie in [Linear](Linear.md) sei $L=t$, $0\le\tau=t-s\le n$, $S=s+i,\ T=t+j$, $h=n-i-j$, $R=L(p_A-p_B)/\sigma$ und $D=LG_h/\sigma$. Es sei $\kappa\le p\le1-\kappa$, $H=h+1$, $u=n/L$ mit kleinem $u$. Zur Unterscheidung von den prädiktiven Mitteln nennen wir die normierten Massen und die normierte Zeit

$$
 x=S/L,\qquad y=T/L,\qquad w=H/L,\qquad X=x-1,\quad Y=y-1.
$$

 Wir suchen für feste Ordnung $m\ge1$ Polynome $B,P_+,P_-$ vom Gesamtgrad höchstens $m$ in $(X,Y,w)$ ohne konstantes Glied. Die Koeffizienten von $P_+$ bzw. $P_-$ sind glatte Funktionen einer Variablen $v\ge0$ bzw. $v\le0$, jeweils mit einseitigen Ableitungen an null.

Mit $q$ einer beliebigen festen Verschiebung von Betrag höchstens eins setze

$$
 z=R+q+\sqrt H B,\qquad v=z/\sqrt H,\qquad
 F=R+q+\sqrt H\,P_{\operatorname{sgn}z}(v).
$$

Die gewünschten Eigenschaften sind

$$
 \begin{aligned}
 P_+(0)=P_-(0)&=B=(y-x)b(x,y,w),\qquad b(1,1,0)=\sqrt{2/\pi},\\
 x^{-2}(1+P_+'(0))-y^{-2}(1+P_-'(0))&=O_m(u^{m+1}),                  \tag{1}\\
 (\partial_H-\partial_S-\tfrac12x^{-2}\partial_R^2)F
        &=O_m(u^{m+1}/\sqrt H)\qquad(z>0),\\
 (\partial_H-\partial_T-\tfrac12y^{-2}\partial_R^2)F
        &=O_m(u^{m+1}/\sqrt H)\qquad(z<0).
 \end{aligned}
$$

Sämtliche Koeffizientenfunktionen von $P_\pm$ samt jeder festen Zahl von Ableitungen sollen in $v$ von Gaußgröße sein, also im Betrag durch $C\exp(-c v^2)$ beschränkt. Insbesondere liegen wegen des fehlenden konstanten Glieds die Steigungen von $F$ in $R$ beiderseits zwischen $1-Cu$ und $1+Cu$.

Die zweite Zeile von (1) ist die Flussbedingung. Bei den eingefrorenen Schrittfaktoren $\alpha_0=1/x,\beta_0=1/y$ hat die stationäre Lösung aus [Leiter.md](Leiter.md) rechts und links die asymptotischen linearen Koeffizienten $\beta_0/\alpha_0,\alpha_0/\beta_0$. Multiplikation mit dem jeweiligen Quadrat der Schrittlänge gibt beidseitig $\alpha_0\beta_0$. Genau darauf stimmt (1) die glatte Funktion ab.

## 2. Konstruktion der Polynome

Schreibe $x_+=x,\ x_-=y$, $c_\pm=1/x_\pm$ und Striche für die Ableitung in $v$. Die beiden letzten Differentialausdrücke in (1), multipliziert mit $2\sqrt H$, sind

$$
 P-(v-B)P'+2w(\partial_w-\partial_{x_\pm})P
      +2w(B_w-B_{x_\pm})P'-c_\pm^2 P'' .                            \tag{2}
$$

Wir setzen ihre Taylor-Koeffizienten bis einschließlich Grad $m$ auf null. In beiden Halbräumen verwenden wir auf jeder Stufe zunächst die bereits berechneten niedrigeren Gesamtgrade. Innerhalb eines Grades gehen wir nach steigender Potenz von $w$ vor.

Genauer sei $P^{[d]}$ der homogene Anteil vom Grad $d$. Die rechte Seite der folgenden Gleichung ist für den Koeffizienten $X^iY^j w^k$ vom Grad $d=i+j+k$ bereits bekannt,

$$
 \begin{aligned}
 (\partial_v^2+v\partial_v-1-2w\partial_w)P^{[d]}
   ={}&-2w\,\partial_{x_\pm}P^{[d]}\\
     &+\left[(1-c_\pm^2)P''+
          \{B+2w(B_w-B_{x_\pm})\}P'\right]^{[d]} .                  \tag{3}
 \end{aligned}
$$

Denn der erste Term rechts benutzt die Potenz $w^{k-1}$. Die eckige Klammer ist ein Produkt von Faktoren ohne konstantes Glied. Das gilt auch für $1-c_\pm^2$ nach seiner Taylorentwicklung.

Für den gesuchten Koeffizienten erhalten wir daher auf beiden Halbachsen eine Gleichung

$$
               f_\pm''+v f_\pm'-(1+2k) f_\pm=J_\pm(v).             \tag{4}
$$

Die Randbedingungen sind der gemeinsame Wert $f_+(0)=f_-(0)$ und ein vorgeschriebener Sprung $f_+'(0)-f_-'(0)$, denn alle anderen Terme dieses Grades in der Flussbedingung sind schon bekannt. Der gemeinsame Wert wird zum jeweiligen Koeffizienten von $B$.

**Lösung von (4).** Schreibe $l=1+2k$. Auf der positiven Halbachse ist eine abfallende homogene Lösung

$$
       h_l(v)=\int_v^\infty (t-v)^l\varphi(t)\,dt,
$$

mit $\varphi$ der Standardnormaldichte. Eine zweite, wachsende Lösung ist das ungerade Polynom $g_l(v)=\mathbb E(v+Z)^l$ für standardnormales $Z$. Beide Gleichungen folgen direkt aus partieller Integration. Es ist $h_l(0)>0$, $h_l'(0)<0$, $g_l(0)=0$, $g_l'(0)>0$. Die Wronski-Determinante $W=g_l h_l'-g_l'h_l$ ist $W(0)e^{-v^2/2}$. Die eindeutige Lösung mit Wert null an null und Abfall bei unendlich ist

$$
 g_l(v)\int_v^\infty\frac{h_l(t)J_+(t)}{W(t)}\,dt+
 h_l(v)\int_0^v\frac{g_l(t)J_+(t)}{W(t)}\,dt .                        \tag{5}
$$

Zweimaliges Ableiten gibt (4). Die Gaußschranken folgen unmittelbar aus denen für $J_+$ und $\varphi$. Beim zweiten Integral darf der Faktor $e^{t^2/2}$ bis $v$ wachsen, der Vorfaktor enthält $e^{-v^2/2}$. Polynomfaktoren werden durch Verkleinern der positiven Exponentialkonstante absorbiert. Für die erste Ableitung gilt dasselbe, die höheren folgen aus (4). Für die negative Halbachse verwende die Spiegelung. Zu beiden Lösungen addiere dasselbe Vielfache von $h_l(|v|)$. Diese Ergänzung ändert den Sprung um das Vielfache von $2h_l'(0)\ne0$. Deshalb existiert genau eine passende Lösung des Systems mit dem gewünschten Abfall.

Damit ist die Konstruktion per Induktion möglich. Sie ergibt (1), da die Reste der Taylorentwicklung der rationalen Faktoren in einer festen Umgebung von $(1,1)$ gleichmäßig beschränkt sind und sämtliche Koeffizienten samt ihren Produkten und Ableitungen die benötigten Schranken erfüllen.

Antisymmetrie bei gleichzeitiger Vertauschung $x,y$ und $v\mapsto-v$ folgt aus der Eindeutigkeit. Insbesondere ist $B$ durch $y-x$ teilbar. Im Grad eins ohne $w$ ist $P=(Y-X)\Phi_1(v)$, wobei $\Phi_1(v)=\mathbb E|v+Z|-|v|$ ist. Tatsächlich löst dies (4) homogen und liefert den Sprung $-2(Y-X)$ aus der Flussbedingung. Somit ist $b(1,1,0)=\Phi_1(0)=\sqrt{2/\pi}$. Der Koeffizient von $w$ allein ist nach der Antisymmetrie eine ungerade Funktion von $v$ und verschwindet bei null.
