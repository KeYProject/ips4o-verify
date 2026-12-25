import io.github.gradlenexus.publishplugin.NexusRepositoryContainer
import java.time.Duration

plugins {
    `java-library`
    jacoco
    signing
    `maven-publish`
    id("io.github.gradle-nexus.publish-plugin") version "2.0.0"
    id("me.champeau.jmh") version "0.7.4"
    idea
}

group = "org.key-project.ips4o"
version = "1.0"

repositories {
    mavenCentral()
}

dependencies {
    testImplementation(platform("org.junit:junit-bom:5.14.5"))
    testImplementation("org.junit.jupiter:junit-jupiter-params")
    testRuntimeOnly("org.junit.jupiter:junit-jupiter-engine")
    testRuntimeOnly("org.junit.platform:junit-platform-launcher")
}

tasks.test {
    useJUnitPlatform()
    finalizedBy(tasks.jacocoTestReport)
}

tasks.jacocoTestReport {
    dependsOn(tasks.test)
    reports {
        xml.required.set(true)
        html.required.set(true)
    }
}

tasks.named<me.champeau.jmh.JMHTask>("jmh") {
    jmhVersion.set("1.37")
    warmupIterations.set(2)
    warmup.set("500ms")
    iterations.set(3)
    timeOnIteration.set("500ms")
    fork.set(1)
}

// configure all java components to be published
publishing {
    publications {
        create<MavenPublication>("maven") {
            from(components.getByName("java"))
            pom {
                name = project.name
                description = "A fast and formally verified sorting algorithm."
                url = "https://github.com/keyproject/ips4o-verify"
                licenses {
                    license {
                        name = "Simplified BSD License"
                        url = "https://opensource.org/licenses/BSD-2-Clause"
                    }
                }
                developers {
                    developer {
                        id = "jwiesler"
                        name = "Julian Wiesler"
                        email = "wiesleju@gmail.com"
                        roles = setOf("developer", "verifier")
                    }

                    developer {
                        id = "witt"
                        name = "Sascha Witt"
                        email = "sascha.witt@kit.edu"
                        roles = setOf("developer")
                    }

                    developer {
                        id = "mattulbrich"
                        name = "Mattias Ulbrich"
                        email = "ulbrich@kit.edu"
                        roles = setOf("verifier")
                        url = "https://formal.iti.kit.edu/ulbrich"
                        organization = "Karlsruhe Institute of Technology"
                        organizationUrl = "https://formal.iti.kit.edu"
                    }
                }

                contributors {
                    contributor {
                        name = "Alexander Weigl"
                        email = "weigl@kit.edu"
                        roles = setOf("maintainer")
                        url = "https://formal.iti.kit.edu/weigl"
                        organization = "Karlsruhe Institute of Technology"
                        organizationUrl = "https://formal.iti.kit.edu"
                    }
                }

                issueManagement {
                    system = "Github"
                    url = "https://github.com/keyproject/ips4o-verify/issues"
                }


                scm {
                    connection = "scm:git:https://github.com/keyproject/ips4o-verify"
                    developerConnection = "scm:git:ssh://github.com/keyproject/ips4o-verify.git"
                    url = "https://github.com/keyproject/ips4o-verify"
                }
            }
        }
    }
}


// ossrh requires javadoc and sources https://central.sonatype.org/pages/requirements.html
java {
    sourceCompatibility = JavaVersion.VERSION_1_8
    targetCompatibility = JavaVersion.VERSION_1_8

    withJavadocJar()
    withSourcesJar()
}

signing {
    useGpgCmd()
    sign(publishing.publications["maven"])
}

nexusPublishing {
    repositories(Action<NexusRepositoryContainer> {
        sonatype {
            nexusUrl.set(uri("https://s01.oss.sonatype.org/service/local/"))
            snapshotRepositoryUrl.set(uri("https://s01.oss.sonatype.org/content/repositories/snapshots/"))
        }
    })

    // these are not strictly required. The default timeouts are set to 1 minute. But Sonatype can be really slow.
    // If you get the error "java.net.SocketTimeoutException: timeout", these lines will help.
    connectTimeout = Duration.ofMinutes(3)
    clientTimeout = Duration.ofMinutes(3)
}
